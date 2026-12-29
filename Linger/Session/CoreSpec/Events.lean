module

public import Input.CoreSpec
public import Linger.Os.CoreSpec
public import Linger.Session.CoreSpec.Values
public import Os.CoreSpec
public import Terminal.CoreSpec

public section

namespace Linger.Session

open Linger.Session.Wire (Msg)

@[expose]
def maxClients : Nat := 64

@[expose]
def maxFields : Nat := 64

@[expose]
def recordField (key : String) : Bool :=
  key == "started_by" || key == "description" || key.startsWith "tmux."

@[expose]
def ckptIntervalMs : Nat := 60000

@[expose]
def Ending.told : Ending → List Msg
  | .program outcome => [.ended outcome]
  | .saved signal => [.saved signal]
  | .dismissed => []

structure Peer where
  id : Nat
  cols : UInt32 := 80
  rows : UInt32 := 24
  attached : Bool := false
  mode : Mode := .writable
  seq : Nat := 0
  waiting : Bool := false
  joined : Bool := false
  deriving Repr, DecidableEq, Inhabited

@[expose]
def Peer.follows (c : Peer) : Bool := c.attached && (c.cols == 0 || c.rows == 0)

@[expose]
def Peer.looks (c : Peer) : Bool := if c.attached then c.mode == .readOnly else c.waiting

@[expose]
def Peer.excess (peers : List Peer) : List Nat :=
  (((peers.filter fun c => c.looks && c.attached) ++
            peers.filter fun c => c.looks && !c.attached).drop
        (maxClients / 2)).map
    (·.id)

@[expose]
def Wire.Msg.asks (c : Peer) : Wire.Msg → Bool
  | .attach .. | .kill | .info | .history | .screen | .wait | .upgrade _ | .unknown .. => true
  | .resize .. => !c.attached
  | _ => false

@[expose]
def Wire.Msg.isAttach : Wire.Msg → Bool
  | .attach .. => true
  | _ => false

@[expose]
def Wire.Msg.isResize : Wire.Msg → Bool
  | .resize .. => true
  | _ => false

@[expose]
def Wire.Msg.isUpgrade : Wire.Msg → Bool
  | .upgrade _ => true
  | _ => false

structure Foreground where
  pid : Nat
  argv : List String
  dir : String
  deriving DecidableEq, Repr

structure Observation where
  nowMs : Nat
  wallS : Nat
  login : Bool
  foreground : Option Foreground
  echo : Option Bool := none
  deriving DecidableEq, Repr

inductive Event where
  | connected (id : Nat)
  | msg (id : Nat) (m : Wire.Msg)
  | malformed (id : Nat)
  | closed (id : Nat)
  | ptyOut (chunk : List UInt8)
  | childExited (outcome : Outcome)
  | stopped (outcome : Outcome)
  | signal (signal : UInt8)
  | tick (nowMs : Nat)
  | observed (observation : Observation)
  | checkpointFailed
  | checkpointSaved (wallS : Nat)
  | checkpointLate
  | notified (datagram : List UInt8)
  deriving Repr

@[expose]
def Notify.cap : Nat := 4096

@[expose]
def Notify.keys : Nat := 64

@[expose]
def Notify.perRound : Nat := 16

@[expose]
def Notify.lines : List UInt8 → List (List UInt8)
  | [] => [[]]
  | b :: rest =>
    if b = 0x0A then [] :: Notify.lines rest
    else
      match Notify.lines rest with
      | line :: more => (b :: line) :: more
      | [] => [[b]]

@[expose]
def Notify.assignment : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
    if b = 0x3D then some ([], rest)
    else (Notify.assignment rest).map fun (key, value) => (b :: key, value)

-- \cite{sd-notify}
@[expose]
def Notify.assignments (datagram : List UInt8) : List (List UInt8 × List UInt8) :=
  ((Notify.lines datagram).filterMap Notify.assignment).take Notify.keys

@[expose]
def Notify.readyKey : List UInt8 := [0x52, 0x45, 0x41, 0x44, 0x59]

@[expose]
def Notify.statusKey : List UInt8 := [0x53, 0x54, 0x41, 0x54, 0x55, 0x53]

@[expose]
def Notify.ready (sent : List (List UInt8)) : Bool :=
  sent.any fun d => (Notify.assignments d).contains (Notify.readyKey, [0x31])

@[expose]
def Notify.status (sent : List (List UInt8)) : Option (List UInt8) :=
  ((sent.flatMap Notify.assignments).filterMap fun (key, value) =>
      if key = Notify.statusKey then some value else none).getLast?

@[expose]
def Notify.heard : List Event → List (List UInt8)
  | [] => []
  | .notified d :: evs => d :: Notify.heard evs
  | _ :: evs => Notify.heard evs

structure Owned where
  title : String
  asks : Bool
  notice : Option (List UInt8)
  commands : Commands
  observed : Option Observation
  ready : Bool
  status : Option (List UInt8)
  progress : Option Terminal.Mediation.Progress
  deriving Repr, DecidableEq

@[expose]
def Owned.hear (o : Owned) (title : String) (asks : Bool) (notice : Option (List UInt8))
    (progress : Option (Option Terminal.Mediation.Progress)) (marks : List Terminal.Mediation.Mark)
    (seen : Bool) : Owned :=
  { o with
    title, asks := !seen && (o.asks || asks), notice := if seen then none else notice.or o.notice,
    progress := progress.getD o.progress,
    commands :=
      { running := (marks.foldl Commands.hear o.commands).running,
        finished := if seen then none else (marks.foldl Commands.hear o.commands).finished } }

@[expose]
def Owned.look (o : Owned) : Owned :=
  { o with
    asks := false, notice := none, commands := { o.commands with finished := none } }

@[expose]
def Owned.observe (o : Owned) (observation : Observation) : Owned :=
  { o with observed := some observation }

@[expose]
def Owned.notify (o : Owned) (datagram : List UInt8) : Owned :=
  { o with
    ready := o.ready || Notify.ready [datagram], status := (Notify.status [datagram]).or o.status }

@[expose]
def noticeText (bytes : List UInt8) : Option String :=
  [0, 1, 2, 3].findSome? fun cut =>
    String.fromUTF8? (ByteArray.mk (bytes.take (bytes.length - cut)).toArray)

@[expose]
def cmdlineText (cmdline : Terminal.Mediation.Cmdline) : Option String :=
  match
    [0, 1, 2, 3].findSome? fun cut =>
      (String.fromUTF8?
            (ByteArray.mk (cmdline.bytes.take (cmdline.bytes.length - cut)).toArray)).map
        fun text => (text, cut == 0) with
  | some (text, all) =>
    if text.isEmpty then none else some (if cmdline.whole && all then text else text ++ "…")
  | none => none

@[expose]
def Owned.textKeys : List String := ["title", "notice", "lastcmd", "status_text"]

@[expose]
def Owned.texts (o : Owned) : List (String × String) :=
  (if o.title.isEmpty then [] else [("title", o.title)]) ++
    (match o.notice.bind noticeText with
    | some text => if text.isEmpty then [] else [("notice", text)]
    | none => []) ++
    ((o.commands.finished.bind fun f => cmdlineText f.cmdline).map (("lastcmd", ·))).toList ++
    match o.status.bind noticeText with
    | some text => if text.isEmpty then [] else [("status_text", text)]
    | none => []

@[expose]
def clock : List Event → Nat
  | [] => 0
  | .tick now :: evs => max now (clock evs)
  | _ :: evs => clock evs

inductive Effect (Plan : Type) where
  | send (id : Nat) (m : Msg)
  | replay (id : Nat) (plan : Plan)
  | restart (id : Nat) (since : Nat × Nat)
  | close (id : Nat)
  | writePty (bytes : List UInt8)
  | resizePty (cols rows : UInt32)
  | stopProgram
  | hangUp
  | checkpoint
  | dropCheckpoint
  | finalScreen
  | dropFinalScreen
  | record (record : Record)
  | exit
  | upgrade (id : Nat) (exe : List UInt8)
  deriving Repr, DecidableEq

@[expose]
def seenBy (roster : List Peer) : Bool := roster.any (·.attached)

@[expose]
def Event.ends (seen : Bool) : Event → Option (Ending × Bool)
  | .childExited outcome => some (.program outcome, !seen || outcome.interrupts)
  | .stopped outcome => some (.program outcome, false)
  | .signal number => some (.saved number, true)
  | _ => none

@[expose]
def Event.programEnd (killed : Bool) (outcome : Outcome) : Event :=
  if killed then .stopped outcome else .childExited outcome

@[expose]
def Event.stopsDaemon : Event → Bool
  | .signal _ => true
  | _ => false

@[expose]
def Effect.rendered {Plan : Type} : Effect Plan → Bool
  | .send _ (.output _) | .send _ (.infoReply _) => true
  | _ => false

@[expose]
def Effect.infoPayload {Plan : Type} : Effect Plan → Option (List UInt8)
  | .send _ (.infoReply bytes) => some bytes
  | _ => none

@[expose]
def Effect.outputPayload {Plan : Type} : Effect Plan → Option (List UInt8)
  | .send _ (.output bytes) => some bytes
  | _ => none

@[expose]
def Effect.resizes {Plan : Type} : Effect Plan → Bool
  | .resizePty _ _ => true
  | _ => false

@[expose]
def Effect.replays {Plan : Type} : Effect Plan → Bool
  | .replay .. => true
  | _ => false

@[expose]
def Effect.restarts {Plan : Type} : Effect Plan → Bool
  | .restart .. => true
  | _ => false

@[expose]
def Effect.sizes {Plan : Type} : Effect Plan → Bool
  | .send _ (.sized ..) => true
  | _ => false

@[expose]
def Effect.stops {Plan : Type} : Effect Plan → Bool
  | .stopProgram => true
  | _ => false

@[expose]
def Effect.hangsUp {Plan : Type} : Effect Plan → Bool
  | .hangUp => true
  | _ => false

@[expose]
def Effect.saves {Plan : Type} : Effect Plan → Bool
  | .checkpoint => true
  | _ => false

@[expose]
def Effect.isOutput {Plan : Type} : Effect Plan → Bool
  | .send _ (.output _) => true
  | _ => false

@[expose]
def Effect.tells {Plan : Type} : Effect Plan → Bool
  | .send _ (.ended _) | .send _ (.saved _) => true
  | _ => false

@[expose]
def Effect.final {Plan : Type} : Effect Plan → Bool
  | .record _ | .finalScreen | .exit => true
  | _ => false

@[expose]
def Effect.Fits {Plan : Type} : Effect Plan → Prop
  | .send _ m => m.Fits
  | _ => True

@[expose]
def Effect.OneReply {Plan : Type} (id : Nat) (effs : List (Effect Plan)) : Prop :=
  effs.all (!·.rendered) ∨
    ∃ pre frames post,
      effs = pre ++ frames ++ Effect.send id .done :: post ∧
        frames.all (·.rendered) ∧ (pre ++ post).all (!·.rendered)

@[expose]
def Event.endsWith {Plan : Type} : Event → List (Effect Plan)
  | .childExited _ => [.finalScreen]
  | .signal _ => [.hangUp]
  | _ => []

@[expose]
def Ending.effects {Plan : Type} (ev : Event) (peers : List Peer) (flush : List (Effect Plan)) :
    List (Effect Plan) :=
  match ev.ends (peers.any (·.attached)) with
  | none => []
  | some (ending, keep) =>
    ev.endsWith ++ flush ++
      (peers.filter fun p => p.attached || p.waiting).flatMap
        (fun p => ending.told.map (Effect.send p.id)) ++
      peers.map (fun p => Effect.close p.id) ++
      [.record ending.record, if keep then .checkpoint else .dropCheckpoint, .exit]

@[expose]
def Effect.drops {Plan : Type} : Effect Plan → Bool
  | .dropCheckpoint => true
  | _ => false

@[expose]
def Effect.leaves {Plan : Type} (effs : List (Effect Plan)) : Option (Record × Bool) :=
  effs.foldl
    (fun left eff =>
      match eff with
      | .record ending => some (ending, false)
      | .checkpoint => left.map fun l => (l.1, true)
      | .dropCheckpoint => left.map fun l => (l.1, false)
      | _ => left)
    none

@[expose]
def Ending.keys : List String := ["saved", "signal", "outcome", "exit", "kept"]

@[expose]
def Effect.exits {Plan : Type} : Effect Plan → Bool
  | .exit => true
  | _ => false

@[expose]
def Effect.afterEnd {Plan : Type} : Effect Plan → Bool
  | .send .. | .replay .. | .close _ | .dropCheckpoint | .dropFinalScreen | .stopProgram => true
  | _ => false

@[expose]
def Effect.sendsTo {Plan : Type} (id : Nat) : Effect Plan → Bool
  | .send to _ => to == id
  | _ => false

@[expose]
def Effect.replaysTo {Plan : Type} (id : Nat) : Effect Plan → Bool
  | .replay to _ => to == id
  | _ => false

@[expose]
def focusOut : List UInt8 := [0x1B, 0x5B, 0x4F]

@[expose]
def focusIn : List UInt8 := [0x1B, 0x5B, 0x49]

@[expose]
def Effect.closeOnly {Plan : Type} : Effect Plan → Bool
  | .checkpoint => true
  | .writePty bytes => bytes == focusOut
  | .resizePty _ _ => true
  | .restart .. => true
  | _ => false

@[expose]
def Event.isTick : Event → Bool
  | .tick _ => true
  | _ => false

@[expose]
def Kill.reached (attached : Bool) (mode : Mode) : List Wire.Msg → Bool
  | [] => false
  | .kill :: rest => mode != .readOnly || Kill.reached attached mode rest
  | .attach asked _ _ :: rest =>
    if attached then Kill.reached attached mode rest else Kill.reached true asked rest
  | .detachAll :: rest => (mode == .readOnly || !attached) && Kill.reached attached mode rest
  | _ :: rest => Kill.reached attached mode rest

@[expose]
def Kill.only {Plan : Type} (id : Nat) : List (Effect Plan) → Bool
  | [.stopProgram, .close closed] => closed == id
  | _ => false

@[expose]
def Event.kills (client? : Nat → Option Peer) : Event → Bool
  | .msg id m => (client? id).any fun c => Kill.reached c.attached c.mode [m]
  | _ => false

@[expose]
def Event.joins : Event → List Nat
  | .connected id => [id]
  | _ => []

@[expose]
def Event.leaves (client? : Nat → Option Peer) : Event → Bool
  | .closed _ => true
  | .malformed id => (client? id).isSome
  | _ => false

@[expose]
def Event.detachesAll (client? : Nat → Option Peer) : Event → Bool
  | .msg id .detachAll => (client? id).any (·.mode == .writable)
  | _ => false

@[expose]
def Effect.only {Plan : Type} (id : Nat) : Effect Plan → Bool
  | .send to _ | .close to => to == id
  | .checkpoint => true
  | _ => false

@[expose]
def Effect.ptySize {Plan : Type} : Effect Plan → Option (Nat × Nat)
  | .resizePty cols rows => some (cols.toNat, rows.toNat)
  | _ => none

@[expose]
def Effect.pty? {Plan : Type} : Effect Plan → Option (List UInt8)
  | .writePty bytes => some bytes
  | _ => none

structure Rights where
  attached : Bool
  mode : Mode
  deriving Repr, DecidableEq

@[expose]
def Rights.of (c : Peer) : Rights := ⟨c.attached, c.mode⟩

@[expose]
def Rights.watcher (r : Rights) : Bool := r.attached && r.mode == .readOnly

@[expose]
def Rights.inert (client : Option Peer) : Bool := (client.map Rights.of).all Rights.watcher

@[expose]
def Rights.read : Rights → List Wire.Msg → Rights
  | r, [] => r
  | r, .attach asked _ _ :: rest =>
    if r.attached then Rights.read r rest else Rights.read ⟨true, asked⟩ rest
  | r, .kill :: rest => if r.mode == .readOnly then Rights.read r rest else r
  | r, .detachAll :: rest =>
    if r.mode == .readOnly || !r.attached then Rights.read r rest else ⟨false, r.mode⟩
  | r, _ :: rest => Rights.read r rest

@[expose]
def Rights.after (client? : Nat → Option Peer) (ev : Event) (id : Nat) : Option Rights :=
  match ev with
  | .connected i =>
    if i == id && (client? id).isNone then some ⟨false, .writable⟩ else (client? id).map Rights.of
  | .msg i m =>
    if i == id then (client? id).map fun c => Rights.read (Rights.of c) [m]
    else
      match m with
      | .detachAll =>
        if (client? i).any (·.mode == .writable) then (client? id).map fun c => ⟨false, c.mode⟩
        else (client? id).map Rights.of
      | _ => (client? id).map Rights.of
  | .malformed i => if i == id then none else (client? id).map Rights.of
  | .closed i => if i == id then none else (client? id).map Rights.of
  | _ => (client? id).map Rights.of

@[expose]
def Unknown.is : Wire.Msg → Bool
  | .unknown _ _ => true
  | _ => false

@[expose]
def Unknown.refusal {Plan : Type} (id : Nat) : Effect Plan :=
  .send id (.err "unknown message".toUTF8.toList)

@[expose]
def keyModes (m : Terminal.Vt.Modes) : Input.Modes where
  appCursor := m.appCursor
  bracketedPaste := m.bracketedPaste
  tracking :=
    if m.mouse = 9 then .x10
    else
      if m.mouse = 1000 then .normal
      else if m.mouse = 1002 then .button else if m.mouse = 1003 then .any else .off
  coding :=
    match m.mouseEncoding with
    | .none => .x10
    | .utf8 => .utf8
    | .sgr => .sgr
    | .urxvt => .urxvt
    | .pixels => .pixels

@[expose]
def Hears.onScreen (size : Nat × Nat) : Input.Event → Input.Event
  | .mouse e =>
    .mouse
      { e with
        column := min e.column (size.1 - 1), row := min e.row (size.2 - 1) }
  | e => e

@[expose]
def Hears.enc (modes : Terminal.Vt.Modes) (size : Nat × Nat) (e : Input.Event) : List UInt8 :=
  Input.Event.bytes (keyModes modes) (Hears.onScreen size e)

@[expose]
def Size.sizes (c : Peer) : Bool := c.attached && c.mode == .writable && c.cols != 0 && c.rows != 0

@[expose]
def Size.owner (roster : List Peer) : Option Peer :=
  roster.foldl (fun best c => if Size.sizes c && best.all (·.seq ≤ c.seq) then some c else best)
    none

@[expose]
def Size.placed (roster : List Peer) (c : Peer) : List Peer :=
  roster.map fun b => if b.id == c.id then c else b

@[expose]
def Size.next (size : Nat × Nat) (cols rows : UInt32) : Option (Nat × Nat) :=
  if
      (size.1 == cols.toNat && size.2 == rows.toNat) ||
        (size.1 == Terminal.Vt.clampDim cols.toNat &&
          size.2 == Terminal.Vt.clampDim rows.toNat) then
    none
  else some (Terminal.Vt.clampDim cols.toNat, Terminal.Vt.clampDim rows.toNat)

@[expose]
def Size.ask (roster : List Peer) (c : Peer) (fresh : Bool) (size : Nat × Nat) :
    Wire.Msg → Option (Option (Nat × Nat) × Peer × Bool)
  | .attach mode cols rows =>
    if c.attached then some (none, c, fresh)
    else
      some
        (if
              Size.sizes
                { c with
                  attached := true, mode, cols, rows } then
            Size.next size cols rows
          else none,
          { c with
            attached := true, mode, cols, rows },
          true)
  | .resize cols rows =>
    if c.attached then
      some
        (if
              Size.sizes
                { c with
                  cols, rows } then
            Size.next size cols rows
          else none,
          { c with
            cols, rows },
          true)
    else
      some
        (if (Size.owner (Size.placed roster c)).isNone && cols != 0 && rows != 0 then
            Size.next size cols rows
          else none,
          c, fresh)
  | .typed =>
    if c.attached && c.mode == .writable then
      some (if Size.sizes c then Size.next size c.cols c.rows else none, c, true)
    else some (none, c, fresh)
  | .kill => if c.mode == .readOnly then some (none, c, fresh) else none
  | .detachAll => if c.mode == .readOnly || !c.attached then some (none, c, fresh) else none
  | _ => some (none, c, fresh)

@[expose]
def Size.asks (roster : List Peer) : Peer → Bool → Nat × Nat → List Wire.Msg → List (Nat × Nat)
  | _, _, _, [] => []
  | c, fresh, size, m :: rest =>
    match Size.ask roster c fresh size m with
    | none => []
    | some (next, c', fresh') => next.toList ++ Size.asks roster c' fresh' (next.getD size) rest

@[expose]
def Size.heir (roster : List Peer) (id : Nat) (size : Nat × Nat) : List (Nat × Nat) :=
  if (Size.owner roster).any (·.id == id) then
    ((Size.owner (roster.filter (·.id != id))).bind fun c => Size.next size c.cols c.rows).toList
  else []

@[expose]
def Size.owed (client? : Nat → Option Peer) (roster : List Peer) (size : Nat × Nat) :
    Event → List (Nat × Nat)
  | .msg id m =>
    match client? id with
    | none => []
    | some c => Size.asks roster c false size [m]
  | .malformed id | .closed id => Size.heir roster id size
  | _ => []

@[expose]
def Size.after (client? : Nat → Option Peer) (roster : List Peer) (size : Nat × Nat) (ev : Event) :
    Nat × Nat := (Size.owed client? roster size ev).getLast?.getD size

@[expose]
def Size.freshens (roster : List Peer) (c : Peer) (size : Nat × Nat) (m : Wire.Msg) : Bool :=
  (Size.ask roster c false size m).any (·.2.2)

@[expose]
def Size.keeps (c c' : Peer) : Bool := c'.cols == c.cols && c'.rows == c.rows && c'.seq == c.seq

@[expose]
def Size.records (client? : Nat → Option Peer) (roster : List Peer) (size : Nat × Nat)
    (after : List Peer) : Event → Bool
  | .msg id m =>
    after.all fun c' =>
      if c'.id == id then
        (client? id).all fun c =>
          ((Size.ask roster c false size m).elim c (·.2.1)).cols == c'.cols &&
            ((Size.ask roster c false size m).elim c (·.2.1)).rows == c'.rows &&
            (if Size.freshens roster c size m then after.all fun b => b.id == id || b.seq < c'.seq
            else c.seq == c'.seq)
      else (client? c'.id).all fun c => Size.keeps c c'
  | _ => after.all fun c' => (client? c'.id).all fun c => Size.keeps c c'

@[expose]
def trace {S E F : Type} (step : S → E → S × List F) (s : S) : List E → S × List F
  | [] => (s, [])
  | ev :: evs =>
    let r := step s ev
    let rest := trace step r.1 evs
    (rest.1, r.2 ++ rest.2)

inductive Origin (V : Type) where
  | boot (vt : V) (fields metadata : List (String × String))
  | handed (bytes : List UInt8)

@[expose]
def Origin.start {V S W : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) : Origin V → Option S
  | .boot vt fields metadata => some (boot vt fields metadata)
  | .handed bytes => (load bytes).map (·.1)

@[expose]
def reach {V S W F : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List F) (o : Origin V)
    (pre : List Event) : Option S := (o.start boot load).map fun s => (trace step s pre).1

@[expose]
def Origin.holds {V : Type} (p : V → Prop) : Origin V → Prop
  | .boot vt _ _ => p vt
  | .handed _ => True

@[expose]
def traceAfter {V S W F : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List F) (o : Origin V)
    (pre rest : List Event) : Option (List F) :=
  (reach boot load step o pre).map fun s => (trace step s rest).2

@[expose]
def saveAt {V S W F : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List F)
    (save : S → W → Option (List UInt8)) (o : Origin V) (pre : List Event) (w : W) :
    Option (List UInt8) := (reach boot load step o pre).bind (save · w)

@[expose]
def Trace.unended (pre : List Event) : Bool := pre.all fun ev => (ev.ends true).isNone

@[expose]
def DetachAll.effects {Plan : Type} (roster : List Peer) (unsaved : Bool) (id : Nat) :
    List (Effect Plan) :=
  (if unsaved && roster.any (·.attached) then [.checkpoint] else []) ++
    (roster.filter (·.attached)).flatMap (fun p => [Effect.send p.id .detached, .close p.id]) ++
    [.send id .done]

@[expose, reducible]
def EndingProtocol {V S W T Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (peers : S → List Peer) (terminal : S → T) : Prop :=
  (∀ (o : Origin V) (pre : List Event) (ev : Event),
      ((ev.ends true).isSome = true →
          (Trace.unended pre = true →
              (reach boot load step o pre).map (fun s => (step s ev).2) =
                (reach boot load step o pre).map
                  (fun s => Ending.effects ev (peers s) ((step s ev).2.filter Effect.isOutput))) ∧
            (reach boot load step o (pre ++ [ev])).map terminal =
              (reach boot load step o pre).map terminal) ∧
        ((ev.ends true).isNone = true →
          (reach boot load step o pre).all (fun s => (step s ev).2.all (!·.final)) = true ∧
            ((∀ e ∈ pre, (e.ends true).isNone) →
              (reach boot load step o pre).all (fun s => (step s ev).2.all (!·.tells)) = true))) ∧
    ∀ (o : Origin V) (pre : List Event) (id : Nat),
      (∀ e ∈ pre, (e.ends true).isNone) →
        (reach boot load step o pre).all
            (fun s =>
              !(peers s).any (·.id == id) ||
                (peers (step s (.msg id .wait)).1).any fun p => p.id == id && p.waiting) =
          true

@[expose, reducible]
def WritersOnly {V S W T Plan : Type} [DecidableEq Plan]
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Peer) (roster : S → List Peer) (terminal : S → T)
    (size : S → Nat × Nat) (wake : S → Option Nat) (live : V → Prop) : Prop :=
  ∀ (o : Origin V) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg),
    (reach boot load step o pre).all
          (fun s =>
            (!Rights.inert (client? s id) ||
                (step s (.msg id m)).2.all (Effect.only id) &&
                  (step s (.malformed id)).2.all (Effect.only id)) &&
              (client? s id).all
                (fun _ => !Unknown.is m || (step s (.msg id m)).2 == [Unknown.refusal id]) &&
              (client? (step s ev).1 id).map Rights.of == Rights.after (client? s) ev id &&
              ((roster (step s ev).1).map (·.id)).isSublist ((roster s).map (·.id) ++ ev.joins) &&
              (step s ev).2.filterMap Effect.ptySize ==
                (bif Trace.unended pre then Size.owed (client? s) (roster s) (size s) ev else []) &&
              (!Trace.unended pre ||
                Size.records (client? s) (roster s) (size s) (roster (step s ev).1) ev)) =
        true ∧
      (o.holds live →
        (reach boot load step o pre).all
            (fun s =>
              size (step s ev).1 ==
                bif Trace.unended pre then Size.after (client? s) (roster s) (size s) ev
                else size s) =
          true) ∧
      (reach boot load step o (pre ++ [.msg id m])).map terminal =
        (reach boot load step o pre).map
          (fun s =>
            bif Rights.inert (client? s id) || Unknown.is m then terminal s
            else terminal (step s (.msg id m)).1) ∧
      (reach boot load step o (pre ++ [.malformed id])).map terminal =
        (reach boot load step o pre).map
          (fun s =>
            bif (step s (.malformed id)).2.any (·.resizes) then terminal (step s (.malformed id)).1
            else terminal s) ∧
      ∀ s,
        reach boot load step o pre = some s →
          ∀ c,
            client? s id = some c →
              c.mode = .writable →
              (step s (.msg id .detachAll)).2.dropWhile (·.pty?.isSome) =
                  DetachAll.effects (roster s)
                    ((wake s).any fun w => (step s (.tick w)).2.any Effect.saves) id ∧
                (c.attached = false →
                  Trace.unended pre = true →
                  ∀ exe, (step s (.msg id (.upgrade exe))).2 = [.upgrade id exe])

@[expose, reducible]
def StopsExactly {V S W T Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Peer) (terminal : S → T) (stop : Bool → Stop.Ask)
    (ended : Bool → Outcome → Event) (o : Origin V) (pre : List Event) (ev : Event) (id : Nat)
    (m : Wire.Msg) (gone : UInt32 → Nat → Nat → Bool) (member reaches : Nat → Nat → Bool) : Prop :=
  ∀ (program : Nat) (alive : List Nat),
    alive.all (member program) = true →
      (reach boot load step o pre).all
            (fun s =>
              (!((step s ev).2.any Effect.stops) || ev.kills (client? s)) &&
                (!((step s ev).2.any Effect.hangsUp) || ev.stopsDaemon)) =
          true ∧
        (reach boot load step o pre).all
            (fun s =>
              (!((step s ev).2.any Effect.saves) ||
                  (ev.isTick || ev.leaves (client? s) || ev.detachesAll (client? s) ||
                    (ev.ends true).isSome)) &&
                (!Trace.unended pre || !((step s ev).2.any Effect.drops) ||
                  (ev.ends true).isSome)) =
          true ∧
        (reach boot load step o pre).all
            (fun s =>
              !Trace.unended pre || !(Event.msg id m).kills (client? s) ||
                Kill.only id (step s (.msg id m)).2) =
          true ∧
        (reach boot load step o (pre ++ [.msg id m])).map terminal =
          (reach boot load step o pre).map
            (fun s =>
              bif (Event.msg id m).kills (client? s) then terminal s
              else terminal (step s (.msg id m)).1) ∧
        (reach boot load step o pre).all (fun s => (step s (.closed id)).2.all Effect.closeOnly) =
          true ∧
        (reach boot load step o (pre ++ [.closed id])).map terminal =
          (reach boot load step o pre).map
            (fun s =>
              bif (step s (.closed id)).2.any (·.resizes) then terminal (step s (.closed id)).1
              else terminal s) ∧
        (∀ killed, stop killed = Stop.askOf killed) ∧
        (∀ killed outcome, ended killed outcome = Event.programEnd killed outcome) ∧
        Stop.survivors (reaches program) gone Os.hangMs alive (stop true) = []

@[expose, reducible]
def EndedAnswers {V S W Plan : Type} [DecidableEq Plan]
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Peer) : Prop :=
  (∀ (o : Origin V) (pre : List Event) (ev : Event),
      Trace.unended pre = false →
        (reach boot load step o pre).all (fun s => (step s ev).2.all Effect.afterEnd) = true) ∧
    ∀ (o : Origin V) (pre post : List Event) (ev : Event) (e : Ending) (id : Nat) (m : Wire.Msg),
      Trace.unended pre = true →
        (ev.ends true).map Prod.fst = some e →
        (reach boot load step o (pre ++ ev :: post)).all
            (fun s =>
              (client? s id).all fun c =>
                (!Wire.Msg.asks c m || (step s (.msg id m)).2.any (Effect.sendsTo id)) &&
                  (m != .wait || (step s (.msg id m)).2 == e.told.map (Effect.send id)) &&
                  (!m.isResize ||
                    (step s (.msg id m)).2 ==
                      (if c.attached then [] else e.told.map (Effect.send id))) &&
                  (m != .typed || (step s (.msg id m)).2 == []) &&
                  (!m.isUpgrade || c.attached || c.mode != .writable ||
                    (step s (.msg id m)).2 == e.told.map (Effect.send id)) &&
                  (m != .kill || !(Event.msg id m).kills (client? s) ||
                    (step s (.msg id m)).2 ==
                      (if e.outlived then [Effect.stopProgram] else []) ++
                        [Effect.dropCheckpoint, Effect.dropFinalScreen] ++
                        e.told.map (Effect.send id) ++
                        [Effect.close id]) &&
                  (!m.isAttach || c.attached ||
                    (step s (.msg id m)).2.any (Effect.replaysTo id) &&
                      (step s (.msg id m)).2.filter (fun f => f.sendsTo id && !f.sizes) ==
                        e.told.map (Effect.send id) &&
                      !(step s (.msg id m)).2.contains Effect.dropCheckpoint)) =
          true

end Linger.Session
