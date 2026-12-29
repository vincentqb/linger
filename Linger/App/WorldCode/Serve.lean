module

public import Linger.App.WorldCode.Api
public import Linger.App.CoreCode.Serve -- shake: keep
import Linger.App.CoreCode.Json
public import Linger.App.CoreCode.Peer -- shake: keep
import Terminal.CoreCode.Vt
import Terminal.CoreCode.Mediation
public import Std.Sync.Mutex
import Linger.App.CoreCode.Screener
import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Client
import Linger.App.CoreCode.Here
import Os.CoreCode.Write

public section

namespace Linger.App.Serve.Shell

open Os.Shell

def saidCap : Nat := 32

def sampleMs : Nat := 1000

private structure Control where
  number : Nat
  asker : Option Id
  handed : List Handed

private structure Typing where
  number : Nat
  asker : Option Id
  bytes : List UInt8

private structure Room where
  outbox : List ExactJSON.Value := []
  controls : List Control := []
  typing : List Typing := []
  broken : Bool := false

private def Room.queue (r : Room) (sent : List ExactJSON.Value) (controls : List Control) : Room :=
  { r with
    outbox := r.outbox ++ sent, controls := r.controls ++ controls }

private def Room.written (r : Room) : Room := { r with outbox := r.outbox.drop 1 }

private def Room.said (r : Room) (number : Nat) : Room :=
  { r with controls := r.controls.eraseP (·.number == number) }

private def Room.parted (r : Room) (number : Nat) : Room :=
  { r with controls := r.controls.filter (·.number != number) }

private def Room.types (r : Room) (typing : Typing) : Room :=
  { r with typing := r.typing ++ [typing] }

private def Room.typed (r : Room) (number : Nat) : Room :=
  { r with typing := r.typing.eraseP (·.number == number) }

private def Room.failed (r : Room) : Room := { r with broken := true }

structure Waker where
  woken : UInt32
  waking : UInt32
  opened : Std.Mutex Bool

def Waker.new : IO Waker := do
  let (woken, waking) ← socketPair
  try
    setNonblock waking
  catch err =>
    Os.Shell.close woken
    Os.Shell.close waking
    throw err
  return { woken, waking, opened := ← Std.Mutex.new true }

def Waker.wake (w : Waker) : IO Unit :=
  w.opened.atomically do
    if ← get then
      try
        discard <| write w.waking (ByteArray.mk #[1]) 0
      catch _ =>
        pure ()

def Waker.take (w : Waker) : IO Unit := do
  let revents ← poll #[w.woken] #[POLLIN] 0
  if (revents[0]?.getD 0) != 0 then
    discard <| read w.woken 65536

def Waker.close (w : Waker) : IO Unit :=
  w.opened.atomically do
    if ← get then
      set false
      Os.Shell.close w.woken
      Os.Shell.close w.waking

private structure Shared where
  state : State := Linger.App.Serve.impl.init
  room : Room := {}
  sampling : Bool := false
  ended : Bool := false
  drained : Bool := false
  silent : Bool := false
  following : Nat := 0
  mirrors : Nat := 0
  followed : List (Id × Nat) := []
  leaves : List (Nat × Waker) := []
  takers : List (Nat × Waker) := []
  heldBack : List (Id × Waker) := []
  typists : List (Nat × Bool) := []
  quit : Waker
  follows : Nat := 0
  quiet : Nat := 0

private def Shared.free (s : Shared) : Bool :=
  let followed (number : Nat) : Bool := s.followed.any (·.2 == number)
  let unasked :=
    s.room.controls.countP (fun c => c.asker.isNone && followed c.number) +
      s.room.typing.countP fun t => t.asker.isNone && followed t.number
  s.room.broken ||
    awaiting Linger.App.Serve.impl.lines Linger.App.Serve.impl.listings s.state +
        s.room.outbox.length +
        unasked +
        s.typists.countP (!followed ·.1) <
      maxInFlight

private def Shared.unsampled (s : Shared) : Bool :=
  !s.sampling && !s.ended && !s.room.broken &&
    (Linger.App.Serve.impl.subscription s.state).any fun id =>
      !(Linger.App.Serve.impl.listings s.state).contains id

private def reroom (wake : Std.Condvar) (change : Room → Room) : Std.AtomicT Shared IO Unit := do
  modify fun s => { s with room := change s.room }
  wake.notifyAll

private def wakeWatch (key : Id) : Std.AtomicT Shared IO Unit := do
  let s ← get
  if let some number := s.followed.lookup key then
    for (holder, waker) in s.leaves do
      if holder == number then
        waker.wake

private def stepShared (wake : Std.Condvar) (ev : Event) :
    Std.AtomicT Shared IO (List (Asker × Api.Request × List UInt8 × String)) := do
  let shared ← get
  let (state, effects) := Linger.App.Serve.impl.step shared.state ev
  let sent : List ExactJSON.Value := effects.filterMap Effect.line?
  let controls : List Control :=
    effects.filterMap fun (effect : Effect) =>
      match effect with
      | .forward key asker handed =>
        (shared.followed.lookup key).map fun number => { number, asker, handed }
      | _ => none
  modify fun s => { s with state }
  reroom wake (·.queue sent controls)
  for control in controls do
    if let some taker := shared.takers.lookup control.number then
      taker.wake
  for (key, _) in shared.state.watches do
    if (Linger.App.Serve.impl.watching state key).isNone then
      wakeWatch key
      modify fun s => { s with followed := s.followed.filter (·.1 != key) }
  for (key, _) in state.watches do
    if (Linger.App.Serve.impl.watching shared.state key).isNone then
      modify fun s =>
          { s with
            followed := s.followed ++ [(key, s.follows)], follows := s.follows + 1 }
  return effects.filterMap fun (effect : Effect) =>
      match effect with
      | .perform asker _ request bytes client => some (asker, request, bytes, client)
      | _ => none

private def shows (shown : Api.Shown) (found : Api.Found) (said : Log String) : Shows :=
  let base : Shows := foundShows found said
  match shown with
  | .nothing => base
  | .bytes bytes => { base with data? := some (Base64.encode bytes.toList) }
  | .rows _ rows => { base with records? := some (Linger.App.Serve.json.records rows) }
  | .text text => { base with text? := some (Serve.clean text) }

private def writer (emit : ExactJSON.Value → IO Unit) (conn : Std.Mutex Shared)
    (wake : Std.Condvar) : IO Unit := do
  let mut writing := true
  while writing do
    let next ←
      conn.atomicallyOnce wake
          (do
            let s ← get
            return !s.room.outbox.isEmpty ||
                !s.ended && !(Linger.App.Serve.impl.turns s.state).isEmpty ||
                s.drained ||
                s.room.broken)
          (do
            let s ← get
            match s.room.outbox with
            | out :: _ =>
              reroom wake (·.written)
              return some out
            | [] =>
              match (Linger.App.Serve.impl.turns s.state).head?.map Turn.event with
              | some ev =>
                if s.ended || s.room.broken then
                  return none
                else
                  let (state, effects) := Linger.App.Serve.impl.step s.state ev
                  let (heldBack, freed) := s.heldBack.partition fun (key, _) => state.waits key != 0
                  modify fun s =>
                      { s with
                        state, heldBack }
                  for (_, waker) in freed do
                    waker.wake
                  return effects.findSome? Effect.line?
              | none =>
                return none)
    match next with
    | none =>
      if ← conn.atomically (return (← get).drained || (← get).room.broken) then
        writing := false
    | some out =>
      try
        emit out
        let wrote ← monotonicMs
        conn.atomically (modify fun s => { s with quiet := wrote })
      catch _ =>
        conn.atomically (reroom wake (·.failed))
        writing := false
      wake.notifyAll

private def sampler (env : Api.Env) (conn : Std.Mutex Shared) (wake : Std.Condvar) : IO Unit := do
  let env := { env with say := fun _ => pure () }
  let mut next := (← monotonicMs) + sampleMs
  let mut sampling := true
  while sampling do
    if ← nap next sampleMs then
      continue
    let open? ←
      conn.atomically do
          let s ← get
          if (Linger.App.Serve.impl.subscription s.state).isNone || s.ended || s.room.broken then
            modify fun s => { s with sampling := false }
            return false
          return true
    if !open? then
      sampling := false
      wake.notifyAll
    else
      let reply ← Api.perform env (.list (.every true false))
      if let .rows _ rows := reply.shown then
        discard <| conn.atomically (stepShared wake (.sampled (Linger.App.Serve.json.records rows)))
        wake.notifyAll
      next := (← monotonicMs) + sampleMs

private def splitRepaint (matched : Nat) (bytes : List UInt8) :
    List UInt8 × List UInt8 × Nat := go matched [] bytes
where go (matched : Nat) (paint : List UInt8) : List UInt8 → List UInt8 × List UInt8 × Nat
    | [] => (paint.reverse, [], matched)
    | b :: rest =>
      let next :=
        if Terminal.Render.syncEnd[matched]? = some b then matched + 1
        else if b = 0x1B then 1 else 0
      if next = Terminal.Render.syncEnd.length then ((b :: paint).reverse, rest, next)
      else go next (b :: paint) rest

private def holds (id : Id) (number : Nat) : Std.AtomicT Shared IO Bool := do
  return (← get).followed.lookup id == some number

private def watchClosed (id : Id) (number : Nat) : Std.AtomicT Shared IO Bool := do
  let s ← get
  return !(← holds id number) || s.ended || s.room.broken

private def leaving {α : Type} (conn : Std.Mutex Shared) (id : Id) (number : Nat)
    (act : UInt32 → IO α) : IO α := do
  let waker ← Waker.new
  try
    conn.atomically do
        modify fun s => { s with leaves := s.leaves ++ [(number, waker)] }
        if ← watchClosed id number then
          waker.wake
    act waker.woken
  finally
    conn.atomically
        (modify fun s =>
          { s with
            leaves := s.leaves.filter fun (entry : Nat × Waker) => entry.2.woken != waker.woken })
    waker.close

private def look (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (mirror : Terminal.Vt.Vt) (left : Log Line) : IO Unit := do
  conn.atomically do
      if ← holds id number then
        discard <| stepShared wake (.watched id (Linger.App.Serve.screen.render mirror) left)
  wake.notifyAll

private inductive Mirror where
  | screen
  | history
  | table

private structure Following where
  mirror : Terminal.Vt.Vt
  scan : Terminal.Mediation.Scan := .ground
  told : List (Option Terminal.Mediation.Clip) := []
  left : Log Line := {}
  painting : Bool := true
  matched : Nat := 0
  restart : Option (Terminal.Vt.Vt × Nat × Nat) := none
  repaint : Array UInt8 := #[]
  dirty : Bool := false
  asking : Bool := false

private def Following.hear (kind : Mirror) (f : Following) : Linger.Session.Wire.Msg → Following
  | .output payload =>
    let { mirror, scan, told, left, painting, matched, restart, repaint, dirty, asking } := f
    let (paint, live, matched) :=
      if painting then splitRepaint matched payload else ([], payload, matched)
    let whole := painting && matched == Terminal.Render.syncEnd.length
    let painting := painting && !whole
    let (left, restart, repaint) :=
      match restart with
      | some (before, entered, kept) =>
        let repaint := repaint ++ paint.toArray
        if painting then (left, some (before, entered, kept), repaint)
        else
          (if kind matches .history then
              Linger.App.Serve.screen.resumed before repaint.toList entered kept left
            else left,
            none, #[])
      | none => (left, none, repaint)
    let dirty := dirty || whole || !live.isEmpty
    match kind with
    | .screen =>
      { mirror := mirror.observe (paint ++ live), scan, told, left, painting, matched, restart,
        repaint, dirty, asking }
    | .history =>
      let (mirror, left) := feedLeaving (mirror.observe paint) live left
      { mirror, scan, told, left, painting, matched, restart, repaint, dirty, asking }
    | .table =>
      let heard := Terminal.Mediation.feed (mirror.feed paint) scan live
      { mirror := heard.vt, scan := heard.scan, told := told ++ heard.clips, left, painting,
        matched, restart, repaint, dirty, asking }
  | .missed entered kept =>
    { f with
      painting := true, matched := 0, scan := .ground, restart := some (f.mirror, entered, kept),
      repaint := #[] }
  | .sized width height =>
    { f with
      mirror := f.mirror.resize width.toNat height.toNat
      restart :=
        f.restart.map fun (before, entered, kept) =>
          (before.resize width.toNat height.toNat, entered, kept)
      painting := true, matched := 0, scan := .ground }
  | _ => f

private def followOn (conn : Std.Mutex Shared) (id : Id) (number : Nat) (kind : Mirror)
    (onLook : Terminal.Vt.Vt → Log Line → List (Option Terminal.Mediation.Clip) → Bool → IO Unit)
    (watched : Api.Watched) (woken : UInt32) (fields : List (String × String))
    (connect : IO (Except Os.Connect.Failure UInt32)) : IO Api.Found := do
  let some cols := (fields.lookup "cols").bind String.toNat? | return .refused
  let some rows := (fields.lookup "rows").bind String.toNat? | return .refused
  unless ← conn.atomically (holds id number) do
    return .done
  let following ← IO.mkRef ({ mirror := Terminal.Vt.Vt.init cols rows } : Following)
  let look (over : Bool) : IO Unit := do
    let f ← following.get
    unless f.painting do
      onLook f.mirror f.left f.told over
      following.modify
          ({ · with
            left := {}, told := [] })
  let person : Linger.Session.Shell.Client.Person :=
    { connect := do
        let connected ← connect
        if connected.toOption.isSome then
          following.modify
              ({ · with
                painting := true, matched := 0, scan := .ground, restart := none, repaint := #[] })
        return connected
      awaits := fun _ => do
        let f ← following.get
        return { fds := #[(woken, POLLIN)], ms := if f.dirty && !f.painting then some 0 else none }
      did := fun _ say => do
        if ← conn.atomically (watchClosed id number) then
          say .left
        else
          let asks ←
            following.modifyGet fun f =>
                if f.dirty && !f.painting then
                  (!f.asking,
                    { f with
                      dirty := false, asking := true })
                else (false, f)
          if asks then
            say .asked
      type := fun bytes => pure bytes.length
      tell := fun messages _ => do
        for message in messages do
          if message == .done then
            following.modify ({ · with asking := false })
            unless ← conn.atomically (watchClosed id number) do
              look false
          else
            following.modify (·.hear kind message)
        return (Linger.Session.Wire.shown messages).length }
  let why ← Linger.Session.Shell.Client.run watched.mode 0 0 person
  match why with
  | .ended _ =>
    look true
  | .refused text =>
    watched.refused (Linger.Session.Shell.Client.replyText "watch refused" text)
  | _ =>
    pure ()
  return match why with
    | .detached => .refused
    | _ => Linger.App.client.attachFound why

private def follow (conn : Std.Mutex Shared) (id : Id) (number : Nat) (kind : Mirror)
    (onLook : Terminal.Vt.Vt → Log Line → List (Option Terminal.Mediation.Clip) → Bool → IO Unit)
    (watched : Api.Watched) : IO Api.Found :=
  leaving conn id number fun woken => do
    let connected ← watched.connect woken
    let closed ← conn.atomically (watchClosed id number)
    let some (fd, fields) := connected | return if closed then .done else .refused
    let again : IO (Except Os.Connect.Failure UInt32) :=
      if kind matches .history then pure (.error .missing) else watched.again
    try
      Linger.Session.Shell.Client.beginningWith fd again
          (followOn conn id number kind onLook watched woken fields)
    catch _ =>
      pure .refused

private def unfollow (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (found : Api.Found) (said : Log String) : IO Unit := do
  conn.atomically do
      if ← holds id number then
        discard <| stepShared wake (.unwatched id found said)
      modify fun s => { s with following := s.following - 1 }
      reroom wake (·.parted number)
  wake.notifyAll

private def targetOf : Api.Request → String
  | .attach _ target _ => target
  | _ => ""

private def followWatch (env : Api.Env) (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id)
    (number : Nat) (history : Bool) (request : Api.Request) : IO Unit := do
  let said ← IO.mkRef ({} : Log String)
  let env :=
    { env with say := fun s => said.modify (Linger.App.Serve.screen.push saidCap · s.text) }
  let found ←
    try
      Api.watch env (targetOf request)
          (follow conn id number (if history then .history else .screen)
            (fun mirror left _ _ => look conn wake id number mirror left))
    catch _ =>
      pure .unknown
  unfollow conn wake id number found (← said.get)

private structure KeyTerminal where
  modes : Option Terminal.Vt.Modes := none
  size : Nat × Nat := (0, 0)
  repaint : Option ((Nat × Nat) × Nat) := some ((0, 0), 0)

private def KeyTerminal.told (t : KeyTerminal) (messages : List Linger.Session.Wire.Msg)
    (parser : Terminal.Vt.Parser) : KeyTerminal :=
  let t :=
    messages.foldl (init := t) fun t message =>
      match message, t.repaint with
      | .sized cols rows, _ => { t with repaint := some ((cols.toNat, rows.toNat), 0) }
      | .output bytes, some (size, matched) =>
        let (_, _, matched) := splitRepaint matched bytes
        if matched = Terminal.Render.syncEnd.length then
          { t with
            size, repaint := none }
        else { t with repaint := some (size, matched) }
      | _, _ => t
  if t.repaint.isNone then { t with modes := some parser.keyModes } else t

private def typist (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (name : String) (types : Api.Types) : IO Unit := do
  repeat
    let next ←
      conn.atomicallyOnce wake
          (do
            let s ← get
            return s.room.typing.any (·.number == number) || s.drained ||
                !s.typists.contains (number, true))
          (do
            let s ← get
            return if s.drained then none else s.room.typing.find? (·.number == number))
    let some { asker, bytes, .. } := next | break
    let quit := (← conn.atomically get).quit
    let (total, heard) ←
      try
        types quit.woken bytes
      catch err =>
        pure (bytes.length, .refused err.toString)
    let answer := Linger.App.Serve.here.answers name total heard
    conn.atomically do
        reroom wake (·.typed number)
        if let some asker := asker then
          if ← holds id number then
            discard <| stepShared wake (.replied id asker answer)
    wake.notifyAll
  conn.atomically (modify fun s => { s with typists := s.typists.filter (·.1 != number) })
  wake.notifyAll

private def converseOn (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (woken : UInt32) (name : String) (connect : IO (Except Os.Connect.Failure UInt32))
    (mode : Linger.Session.Mode) (types : Option Api.Types)
    (told : List Linger.Session.Wire.Msg → IO Unit) : IO Linger.Session.Attach.End := do
  let waker ← Waker.new
  let terminal ← IO.mkRef ({} : KeyTerminal)
  let sizes ← IO.mkRef ([] : List (Id × Nat × Nat))
  let saying ← IO.mkRef (none : Option Id)
  let owed ← IO.mkRef 0
  let waiting : Std.AtomicT Shared IO Nat := do
    if ← watchClosed id number then
      return 0
    return min ((← get).state.waits id) (← owed.get)
  let took : Std.AtomicT Shared IO Nat := do
    let left ← waiting
    owed.modifyGet fun owes => (owes - left, left)
  let type (bytes : List UInt8) : IO Nat := do
    let asker ← saying.get
    conn.atomically (reroom wake (·.types { number, asker, bytes }))
    return bytes.length
  let done (asker : Id) : IO Unit := do
    conn.atomically do
        if ← holds id number then
          discard <| stepShared wake (.replied id asker (.ok (result .done {})))
    wake.notifyAll
  let next : Std.AtomicT Shared IO (Option Control) := do
    if types.isNone then
      return none
    let typable := (← terminal.get).modes.isSome
    return ((← get).room.controls.find? (·.number == number)).filter fun control =>
        typable || !control.handed.any (· matches .keys _)
  let hand (control : Control) (say : Linger.Session.Attach.Event → IO Unit) : IO Unit := do
    saying.set control.asker
    for handed in control.handed do
      let { modes, size, .. } ← terminal.get
      let events := Linger.App.Serve.here.becomes (modes.getD {}) size handed
      for event in events do
        unless control.asker.isNone && event == .asked do
          say event
      match handed, control.asker with
      | .size cols rows, some asker =>
        sizes.modify (· ++ [(asker, cols.toNat, rows.toNat)])
      | .size cols rows, none =>
        terminal.modify ({ · with size := (cols.toNat, rows.toNat) })
      | _, asker =>
        if events.all (· == .typed []) then
          asker.forM done
    saying.set none
    conn.atomically (reroom wake (·.said number))
  let person : Linger.Session.Shell.Client.Person :=
    { connect
      awaits := fun wants =>
        conn.atomically do
          let owes ← owed.get
          let taken := decide ((← waiting) < owes)
          if !wants.hears && !taken && owes != 0 then
            modify fun s =>
                { s with heldBack := s.heldBack.filter (·.2.woken != waker.woken) ++ [(id, waker)] }
          return { fds := #[(woken, POLLIN), (waker.woken, POLLIN)],
                   ms := if !wants.hears && taken || (← next).isSome then some 0 else none }
      did := fun _ say => do
        waker.take
        let taken ← conn.atomically took
        if taken != 0 then
          say (.showed taken)
        repeat
          let (control, closed) ←
            conn.atomically do
                return (← next, ← watchClosed id number)
          if let some control := control then
            hand control say
          else
            if closed then
              say .left
            break
      type
      tell := fun messages parser => do
        terminal.modify (·.told messages parser)
        told messages
        for _ in messages.filter (· == .done) do
          if let (asker, size) :: rest← sizes.get then
            sizes.set rest
            terminal.modify ({ · with size })
            done asker
        owed.modify (· + (Linger.Session.Wire.shown messages).length)
        conn.atomically took
      settle := fun _ say => do
        let held ← owed.modifyGet fun owes => (owes, 0)
        if held != 0 then
          say (.showed held)
        return {} }
  let last : IO Unit := do
    conn.atomically
        (modify fun s =>
          { s with typists := s.typists.map fun (n, more) => (n, more && n != number) })
    wake.notifyAll
  try
    if let some types := types then
      conn.atomically
          (modify fun s =>
            { s with
              typists := s.typists ++ [(number, true)], takers := s.takers ++ [(number, waker)] })
      let typing := typist conn wake id number name types
      if let .error err← (Os.Shell.dedicated "serve's typist" typing).toBaseIO then
        conn.atomically (modify fun s => { s with typists := s.typists.filter (·.1 != number) })
        throw err
    let why ← Linger.Session.Shell.Client.run mode 0 0 person
    let ended := why matches .ended _
    if ended then
      repeat
        let some control ← conn.atomically next | break
        hand control fun
            | .typed bytes =>
              unless bytes.isEmpty do
                discard <| type bytes
            | _ => pure ()
    last
    if ended || why == .unanswered then
      conn.atomicallyOnce wake
          (return !(← get).typists.any (·.1 == number) || (← watchClosed id number)) (pure ())
    unless why == .unanswered do
      conn.atomically do
          if ← holds id number then
            discard <| stepShared wake (.parted id none)
      wake.notifyAll
    return why
  finally
    conn.atomically
        (modify fun s =>
          { s with
            takers := s.takers.filter (·.2.woken != waker.woken)
            heldBack := s.heldBack.filter (·.2.woken != waker.woken) })
    last
    waker.close

private def repaintOf (vt : Terminal.Vt.Vt) : IO (List UInt8) := do
  let mut plan := Terminal.Replay.start vt
  let mut bytes : Array UInt8 := #[]
  repeat
    match Terminal.Replay.next 65536 plan with
    | none =>
      break
    | some (chunk, next) =>
      bytes := bytes ++ chunk.toArray
      plan := next
  return bytes.toList

private def showOn (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (vt : Terminal.Vt.Vt) (hold : Bool) : IO Unit := do
  let shown ← repaintOf vt
  conn.atomically do
      if ← holds id number then
        discard <| stepShared wake (.read id shown)
        discard <| stepShared wake (.parted id none)
  wake.notifyAll
  if hold then
    conn.atomicallyOnce wake (watchClosed id number) (pure ())

private def followWith (env : Api.Env) (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id)
    (number : Nat) (said : IO.Ref (Log String)) (request : Api.Request) (tty : UInt32 → Api.Tty) :
    IO Unit := do
  let env :=
    { env with say := fun s => said.modify (Linger.App.Serve.screen.push saidCap · s.text) }
  let found ←
    try
      leaving conn id number fun woken => do
          let waker ← Waker.new
          let asks : Linger.App.Remote.Asks :=
            { woken := waker.woken
              each := fun write => do
                waker.take
                repeat
                  let waits ←
                    conn.atomically (return (← get).room.controls.find? (·.number == number))
                  let some control := waits | break
                  write control.asker control.handed
                  conn.atomically (reroom wake (·.said number))
              replied := fun asker answer => do
                conn.atomically do
                    if ← holds id number then
                      discard <| stepShared wake (.replied id asker answer)
                wake.notifyAll }
          try
            let far := (targetHost (targetOf request)).isSome
            if far then
              conn.atomically (modify fun s => { s with takers := s.takers ++ [(number, waker)] })
            (·.found) <$>
                Api.perform
                  { env with
                    left := some woken,
                    tty := some { tty woken with asks := if far then some asks else none } }
                  request
          finally
            conn.atomically
                (modify fun s => { s with takers := s.takers.filter (·.2.woken != waker.woken) })
            waker.close
    catch _ =>
      pure .unknown
  unfollow conn wake id number found (← said.get)

private def followAttach (env : Api.Env) (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id)
    (number : Nat) (request : Api.Request) : IO Unit := do
  let said ← IO.mkRef ({} : Log String)
  let told (messages : List Linger.Session.Wire.Msg) : IO Unit := do
    let shown := Linger.Session.Wire.shown messages
    unless shown.isEmpty do
      conn.atomically do
          if ← holds id number then
            discard <| stepShared wake (.read id shown)
      wake.notifyAll
  followWith env conn wake id number said request fun woken =>
      { attach := fun name reaches mode types _ =>
          converseOn conn wake id number woken name reaches.view mode types told
        view := fun _ vt hold => showOn conn wake id number vt hold }

private def lookAt (grid : Table.Grid) (prev : Option Terminal.Vt.Vt) (v : Terminal.Vt.Vt)
    (told : List (Option Terminal.Mediation.Clip)) : Table.Look :=
  { grid,
    passed :=
      { history := Linger.App.Serve.screen.history prev v,
        clips := Linger.App.Serve.screen.clips told } }

private def tableLook (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (look : Table.Look) : IO Unit := do
  conn.atomically do
      if ← holds id number then
        discard <| stepShared wake (.tabled id look)
  wake.notifyAll

private def tablePart (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (last : Option Table.Look) : IO Unit := do
  conn.atomically do
      if ← holds id number then
        discard <| stepShared wake (.parted id last)
  wake.notifyAll

private def wokenWithin (fds : Array UInt32) : IO Bool := do
  let deadline := (← monotonicMs) + Os.hangMs
  repeat
    let now ← monotonicMs
    if deadline ≤ now then
      break
    let revents ← poll fds (fds.map fun _ => POLLIN) (Int32.ofNat (deadline - now))
    if revents.any (· != 0) then
      return true
  return false

private def tableOn (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (said : IO.Ref (Log String)) (woken : UInt32) (name : String)
    (reaches : Linger.Session.Shell.Client.Reaches) (mode : Linger.Session.Mode)
    (types : Option Api.Types) (mirror : Option Api.Watched) : IO Linger.Session.Attach.End := do
  let mirrored ← IO.mkRef (none : Option (Waker × Waker))
  let seen ← IO.mkRef false
  let conversed ← IO.mkRef false
  let parted ← IO.mkRef false
  let refuse (why : String) : Std.AtomicT Shared IO Unit := do
    said.modify (Linger.App.Serve.screen.push saidCap · why)
    if ← holds id number then
      discard <| stepShared wake (.unwatched id .refused (← said.get))
  let refused (why : String) : IO Unit := do
    conn.atomically (refuse why)
    wake.notifyAll
  let alone (over : Waker) : IO Unit := do
    unless ← seen.get do
      let ended ←
        try
          leaving conn id number fun closed => wokenWithin #[closed, over.woken]
        catch _ =>
          pure false
      unless ended do
        conn.atomically do
            unless (← conversed.get) || (← watchClosed id number) do
              refuse (Api.endSays name .lost)
        wake.notifyAll
  let watch (watched : Api.Watched) : IO Unit := do
    let over ← Waker.new
    let done ←
      try
        Waker.new
      catch err =>
        over.close
        throw err
    conn.atomically (modify fun s => { s with mirrors := s.mirrors + 1 })
    let looks : IO Unit := do
      let drawn ← IO.mkRef ([] : Table.Drawn)
      let last ← IO.mkRef (none : Option Terminal.Vt.Vt)
      try
        try
          discard <|
              follow conn id number .table
                (fun vt _ told ending => do
                  let grid ←
                    drawn.modifyGet fun kept =>
                        let (next, grid) := Table.look kept vt
                        (grid, next)
                  let prev ← last.swap (some vt)
                  conn.atomically do
                      unless ← parted.get do
                        if ← holds id number then
                          discard <| stepShared wake (.tabled id (lookAt grid prev vt told))
                        if ending then
                          seen.set true
                  wake.notifyAll)
                { watched with
                  mode, refused }
        catch _ =>
          pure ()
        alone over
      finally
        done.wake
        over.close
        conn.atomically (modify fun s => { s with mirrors := s.mirrors - 1 })
        wake.notifyAll
    match ← (Os.Shell.dedicated "serve's mirror" looks).toBaseIO with
    | .ok _ =>
      mirrored.set (some (over, done))
    | .error err =>
      over.close
      done.close
      conn.atomically (modify fun s => { s with mirrors := s.mirrors - 1 })
      wake.notifyAll
      throw err
  let told (_ : List Linger.Session.Wire.Msg) : IO Unit := do
    if let some watched := mirror then
      if (← mirrored.get).isNone then
        watch watched
  try
    let why ←
      try
        converseOn conn wake id number woken name reaches.view mode types told
      finally
        conn.atomically (conversed.set true)
        if let some (over, _)← mirrored.get then
          over.wake
    if why matches .ended _ then
      if let some watched := mirror then
        if let some (_, done)← mirrored.get then
          discard <| wokenWithin #[done.woken]
        conn.atomically (parted.set true)
        let final ←
          if ← seen.get then
            pure none
          else
            watched.final
        tablePart conn wake id number
            (final.map fun vt => lookAt (Linger.App.Serve.screen.grid vt) none vt [])
    return why
  finally
    if let some (_, done)← mirrored.get then
      done.close

private def tableShow (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (vt : Terminal.Vt.Vt) (hold : Bool) : IO Unit := do
  tablePart conn wake id number (some (lookAt (Linger.App.Serve.screen.grid vt) none vt []))
  if hold then
    conn.atomicallyOnce wake (watchClosed id number) (pure ())

private def followTable (env : Api.Env) (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id)
    (number : Nat) (request : Api.Request) : IO Unit := do
  let said ← IO.mkRef ({} : Log String)
  followWith env conn wake id number said request fun woken =>
      { attach := fun name reaches mode types mirror =>
          tableOn conn wake id number said woken name reaches mode types mirror
        view := fun _ vt hold => tableShow conn wake id number vt hold
        looks := some (tableLook conn wake id number) }

private inductive Follow where
  | watch (history : Bool)
  | attach
  | table

private def Follow.of? : Watch → Option Follow
  | .asked history => some (.watch history)
  | .attaching .. => some .attach
  | .tabling .. => some .table
  | _ => none

private def answer (env : Api.Env) (conn : Std.Mutex Shared) (wake : Std.Condvar) (asker : Asker)
    (request : Api.Request) (bytes : List UInt8) (client : String)
    (followed : Option (Id × Nat × Follow)) : IO Unit := do
  let env := { env with client }
  let tell := env.say
  if let some (id, number, follow) := followed then
    match follow with
    | .watch history =>
      followWatch env conn wake id number history request
    | .attach =>
      followAttach env conn wake id number request
    | .table =>
      followTable env conn wake id number request
    return
  let said ← IO.mkRef ({} : Log String)
  let env :=
    { env with
      say := fun s => said.modify (Linger.App.Serve.screen.push saidCap · s.text)
      input := some (ByteArray.mk bytes.toArray) }
  let reply ← Api.perform env request
  let members := shows reply.shown reply.found (← said.get)
  let start ←
    conn.atomically do
        discard <| stepShared wake (.answered asker reply.found members)
        if let .stream id := asker then
          if let .rows _ rows := reply.shown then
            discard <| stepShared wake (.opened id (Linger.App.Serve.json.records rows))
        if (← get).unsampled then
          modify fun s => { s with sampling := true }
          return true
        return false
  wake.notifyAll
  reply.after
  if start then
    if let .error err← (Os.Shell.dedicated "serve's sampler" (sampler env conn wake)).toBaseIO then
      conn.atomically (modify fun s => { s with sampling := false })
      wake.notifyAll
      tell { text := err.toString }

private structure Machine where
  conn : Std.Mutex Shared
  wake : Std.Condvar
  writing : Task (Except IO.Error Unit)

private def Machine.start (emit : ExactJSON.Value → IO Unit) : IO Machine := do
  let quit ← Waker.new
  let conn ← Std.Mutex.new ({ quiet := ← monotonicMs, quit } : Shared)
  let wake ← Std.Condvar.new
  match ← (Os.Shell.dedicated "serve's writer" (writer emit conn wake)).toBaseIO with
  | .ok writing =>
    return { conn, wake, writing }
  | .error err =>
    quit.close
    throw err

private def Machine.unanswered (m : Machine) (asker : Asker) (followed : Option (Id × Nat × Follow))
    (err : IO.Error) : BaseIO Unit := do
  let said := Linger.App.Serve.screen.push saidCap ({} : Log String) err.toString
  let found := Linger.App.cli.noThread
  let ending : IO Unit :=
    match followed with
    | some (id, number, _) => unfollow m.conn m.wake id number found said
    | none => do
      m.conn.atomically do
          discard <| stepShared m.wake (.answered asker found (shows .nothing found said))
      m.wake.notifyAll
  discard <| ending.toBaseIO

private def hungUp (fd : UInt32) : IO Bool := do
  let revents ← poll #[fd] #[POLLIN] 0
  return (revents[0]?.getD 0) &&& (POLLHUP ||| POLLERR) != 0

private def pieceCap : Nat := if System.Platform.isOSX then 512 else 4096

private def emitBy (gone : IO Bool) (out : ExactJSON.Value) : IO Unit := do
  let bytes := (Serve.line out).toUTF8
  let silence := Linger.Session.Shell.Client.replySilenceMs.toNatClampNeg
  let mut off := 0
  let mut stalled : Option Nat := none
  while off < bytes.size do
    let revents ← poll #[stdoutFd] #[POLLOUT] 200
    let ready := revents[0]?.getD 0
    if ready &&& (POLLERR ||| POLLHUP ||| POLLNVAL) != 0 then
      throw (IO.userError "standard output closed")
    let piece := bytes.extract off (off + pieceCap)
    let mut next : Os.Write.Next := .await
    if ready &&& POLLOUT != 0 then
      next := Os.Write.next piece.size 0 (← write stdoutFd piece 0)
    match next with
    | .done =>
      off := off + piece.size
      stalled := none
    | .write to =>
      off := off + to
      stalled := none
    | .gone =>
      throw (IO.userError "standard output closed")
    | .await =>
      if ← gone then
        let now ← monotonicMs
        match stalled with
        | none =>
          stalled := some now
        | some since =>
          if since + silence ≤ now then
            throw (IO.userError s!"standard output took nothing for {silence} ms once input ended")

private def Machine.hear (env : Api.Env) (m : Machine)
    (read : Except ExactJSON.ReadError ExactJSON.Value) : IO Unit := do
  let performs ←
    m.conn.atomicallyOnce m.wake (return (← get).free)
        (do
          if (← get).room.broken then
            return []
          let performs ← stepShared m.wake (.received read)
          let s ← get
          let performs :=
            performs.map fun (asker, request, bytes, client) =>
              (asker, request, bytes, client,
                match asker with
                | .stream id =>
                  match s.followed.lookup id,
                    (Linger.App.Serve.impl.watching s.state id).bind Follow.of? with
                  | some number, some follow => some (id, number, follow)
                  | _, _ => none
                | .call _ => none)
          modify fun s =>
              { s with
                following :=
                  s.following + performs.countP fun (_, _, _, _, follow) => follow.isSome }
          return performs)
  let spawn : BaseIO Unit := do
    m.wake.notifyAll
    for (asker, request, bytes, client, follow) in performs do
      let answering := answer env m.conn m.wake asker request bytes client follow
      if let .error err← (Os.Shell.dedicated "serve's answer" answering).toBaseIO then
        m.unanswered asker follow err
  spawn

private def Machine.broken (m : Machine) : IO Bool := m.conn.atomically (return (← get).room.broken)

private def awaits (s : State) : Bool := s.watches.any fun (_, w) => w.link?.any (!·.settle.isEmpty)

private def asking (s : State) : Bool := s.watches.any fun (_, w) => (Follow.of? w).isSome

private def Machine.finish (m : Machine) (env : Api.Env) : IO Api.Found := do
  discard <| m.conn.atomically (stepShared m.wake .ended)
  let { quit, following, room, .. } ← m.conn.atomically get
  let timing : Option (Task (Except IO.Error Unit)) ←
    if following == 0 && room.typing.isEmpty then
      pure none
    else
      let silenced : IO Unit := do
        m.conn.atomically (modify fun s => { s with silent := true })
        m.wake.notifyAll
      let timer : IO Unit := do
        discard <| poll #[quit.woken] #[POLLIN] Linger.Session.Shell.Client.replySilenceMs
        silenced
      match ← (Os.Shell.dedicated "serve's silence timer" timer).toBaseIO with
      | .ok timing =>
        pure (some timing)
      | .error err =>
        silenced
        env.say { text := err.toString }
        pure none
  m.conn.atomicallyOnce m.wake
      (do
        let s ← get
        let answered :=
          awaiting Linger.App.Serve.impl.lines Linger.App.Serve.impl.listings s.state == 0 &&
            !asking s.state
        let settled := s.room.broken || !awaits s.state
        return (s.room.broken || answered) &&
            (s.silent || settled && s.room.controls.isEmpty && s.room.typing.isEmpty))
      (do
        for (key, w) in (← get).state.watches do
          if w.link?.any (!·.settle.isEmpty) then
            discard <| stepShared m.wake (.parted key none)
        modify fun s => { s with ended := true }
        for (_, waker) in (← get).leaves do
          waker.wake)
  m.wake.notifyAll
  m.conn.atomicallyOnce m.wake
      (do
        let s ← get
        return s.following == 0 && (s.silent || s.room.typing.isEmpty) &&
            (s.room.broken || s.state.watches.isEmpty && s.room.outbox.isEmpty))
      (modify fun s => { s with drained := true })
  m.wake.notifyAll
  quit.wake
  discard <| IO.wait m.writing
  m.conn.atomicallyOnce m.wake
      (do
        let s ← get
        return !s.sampling && s.following == 0 && s.mirrors == 0 && s.typists.isEmpty)
      (pure ())
  if let some timing := timing then
    discard <| IO.wait timing
  quit.close
  return if (← m.conn.atomically get).room.broken then .refused else .done

private def readLines (woken : Option UInt32) (stop : IO Bool)
    (hear : Except ExactJSON.ReadError ExactJSON.Value → IO Unit) : IO Bool := do
  let fds := #[stdinFd] ++ woken.toList.toArray
  let mut lines := Linger.App.Serve.json.start
  repeat
    let _ ← poll fds (fds.map fun _ => POLLIN) (-1)
    if ← stop then
      return false
    match ← read stdinFd 65536 with
    | none =>
      return true
    | some chunk =>
      let (next, ended) := Linger.App.Serve.json.feed lines chunk.toList
      lines := next
      for line in ended do
        hear (Received.read Linger.App.Serve.json.readLine line)
  return false

private def ticker (noticeMs : Nat) (conn : Std.Mutex Shared) (wake : Std.Condvar) (stop : Waker) :
    IO Unit := do
  let mut ticking := true
  while ticking do
    let now ← monotonicMs
    let left? ←
      conn.atomically do
          let s ← get
          if s.drained || s.room.broken then
            return none
          if s.quiet + noticeMs ≤ now then
            if s.room.outbox.isEmpty then
              discard <| stepShared wake .ticked
            modify fun s => { s with quiet := now }
            return some noticeMs
          return some (s.quiet + noticeMs - now)
    match left? with
    | none =>
      ticking := false
    | some left =>
      let revents ← poll #[stop.woken] #[POLLIN] (Int32.ofNat left)
      if (revents[0]?.getD 0) != 0 then
        ticking := false

def run (env : Api.Env) (noticeMs : Nat := Linger.App.Serve.impl.noticeMs) : IO Api.Found := do
  let ended ← IO.mkRef false
  let m ← Machine.start (emitBy (return (← ended.get) || (← hungUp stdinFd)))
  let stop ← Waker.new
  let ticking ←
    match ← (Os.Shell.dedicated "serve's clock" (ticker noticeMs m.conn m.wake stop)).toBaseIO with
    | .ok ticking =>
      pure ticking
    | .error err =>
      stop.close
      discard <| m.finish env
      throw err
  try
    let read ← (readLines none m.broken (m.hear env)).toBaseIO
    ended.set true
    let found ← m.finish env
    match read with
    | .error err =>
      env.say { text := s!"standard input could not be read: {err}" }
      return .refused
    | .ok _ =>
      return found
  finally
    stop.wake
    discard <| IO.wait ticking
    stop.close

def table (env : Api.Env) (target : String) (readOnly : Bool) : IO Api.Found := do
  let (state, started) := Linger.App.Serve.peer.start target readOnly
  let peer ← Std.Mutex.new state
  let lost ← IO.mkRef false
  let finishing ← IO.mkRef false
  let waker ← Waker.new
  let woken := waker.woken
  try
    let wakeLoop : IO Unit := waker.wake
    let emit := emitBy (return (← finishing.get) || (← hungUp stdinFd))
    let tell (effects : List Table.Peer.Effect) : Std.AtomicT Table.Peer.State IO Unit := do
      for line in Table.Peer.writes effects do
        if !(← lost.get) then
          try
            emit line
          catch _ =>
            lost.set true
            wakeLoop
    peer.atomically (tell started)
    let m ←
      Machine.start fun out => do
          let wakes ←
            peer.atomically do
                let before ← get
                let (next, effects) := Linger.App.Serve.peer.step before (.serve out)
                set next
                tell effects
                return next.opened != before.opened ||
                    Linger.App.Serve.peer.ended next != Linger.App.Serve.peer.ended before
          if wakes then
            wakeLoop
    for line in Table.Peer.asks started do
      m.hear env (.ok line)
    let mut lines := Linger.App.Serve.json.start
    let mut unreadable : Option IO.Error := none
    repeat
      let now ← peer.atomically get
      if Linger.App.Serve.peer.ended now || (← lost.get) || (← m.broken) then
        break
      let fds := if now.opened then #[woken, stdoutFd, stdinFd] else #[woken, stdoutFd]
      let revents ← poll fds (if now.opened then #[POLLIN, 0, POLLIN] else #[POLLIN, 0]) (-1)
      if (revents[0]?.getD 0) != 0 then
        discard <| read woken 64
      if (revents[1]?.getD 0) &&& (POLLERR ||| POLLHUP) != 0 then
        lost.set true
        break
      if now.opened && (revents[2]?.getD 0) != 0 then
        match ← (read stdinFd 65536).toBaseIO with
        | .error err =>
          unreadable := some err
          break
        | .ok none =>
          break
        | .ok (some chunk) =>
          let (next, ended) := Linger.App.Serve.json.feed lines chunk.toList
          lines := next
          for line in ended do
            let asks ←
              peer.atomically do
                  let (next, effects) :=
                    Linger.App.Serve.peer.step (← get)
                      (.pane (Received.read Linger.App.Serve.json.readLine line))
                  set next
                  tell effects
                  return Table.Peer.asks effects
            for ask in asks do
              m.hear env (.ok ask)
    finishing.set true
    let last ← peer.atomically get
    if !Linger.App.Serve.peer.ended last then
      m.hear env
          (.ok
            (ExactJSON.RPC.request (.integer (last.handed + 2)) "session/detach"
              (ExactJSON.toValue ({ subscription := Table.Peer.table } : Subscription))))
    let found ← m.finish env
    if ← lost.get then
      return .refused
    if let some err := unreadable then
      env.say { text := s!"standard input could not be read: {err}" }
      return .refused
    match (← peer.atomically get).ending with
    | some ending =>
      for line in ending.said do
        env.say { text := line }
      return (answerNamed ending.answer ending.code).elim .unknown .heard
    | none =>
      return found
  finally
    waker.close

end Linger.App.Serve.Shell
