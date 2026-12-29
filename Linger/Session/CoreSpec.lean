module

public import Input.CoreSpec
public import Linger.Display.CoreSpec
public import Linger.Os.CoreSpec
public import Linger.Session.CoreSpec.Attach
public import Linger.Session.CoreSpec.Events
public import Linger.Session.CoreSpec.Frozen
public import Linger.Session.CoreSpec.Names
public import Linger.Session.CoreSpec.Values
public import Linger.Target.CoreSpec
public import Os.CoreSpec
public import Terminal.CoreSpec
public import Terminal.CoreSpec.Ops

public section

namespace Linger.Session

open Linger.Session.Wire (Msg)

@[expose]
def shownRows (count : Nat) (row : Nat → Terminal.Vt.Row) : Nat :=
  ((List.range count).reverse.dropWhile fun y =>
      (Terminal.Render.written (row y) .hard).isEmpty).length

@[expose]
def below (count : Nat) (row : Nat → Terminal.Vt.Row) : List Terminal.Render.Write :=
  if shownRows count row < count then [.csi false [shownRows count row + 1, 1] [] 0x48]
  else [.csi false [count, 1] [] 0x48, .control 0x0A]

@[expose]
def renewed {V : Type} (T : Terminal.Ops V) (v : V) : V :=
  let back :=
    T.feed v ((Terminal.Render.handback (T.colCount v)).flatMap Terminal.Render.Write.bytes)
  T.feed back ((below (T.rowCount back) (T.getRow back)).flatMap Terminal.Render.Write.bytes)

@[expose]
def Effect.ptyLeads {Plan : Type} (effs : List (Effect Plan)) : Bool :=
  (effs.dropWhile (·.pty?.isSome)).all (·.pty?.isNone)

@[expose]
def Mediated.after {V Plan : Type} (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (m : V × Terminal.Mediation.Scan) (effs : List (Effect Plan)) :
    Event → V × Terminal.Mediation.Scan
  | .ptyOut chunk => (feed m.1 chunk, (mediate m.1 m.2 chunk).scan)
  | .childExited _ | .stopped _ | .signal _ => (m.1, .ground)
  | _ => ((effs.filterMap Effect.ptySize).foldl (fun v size => resize v size.1 size.2) m.1, m.2)

@[expose, reducible]
def ScreenIsOutput {V S W Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (screen : S → V) (scanner : S → Terminal.Mediation.Scan) (feed : V → List UInt8 → V)
    (resize : V → Nat → Nat → V)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V) : Prop :=
  (∀ (o : Origin V) (pre : List Event) (ev : Event),
      (reach boot load step o (pre ++ [ev])).map (fun s => (screen s, scanner s)) =
        (reach boot load step o pre).map fun s =>
          Mediated.after feed resize mediate (screen s, scanner s) (step s ev).2 ev) ∧
    ∀ (vt : V) (fields metadata : List (String × String)),
      screen (boot vt fields metadata) = vt ∧ scanner (boot vt fields metadata) = .ground

@[expose]
def Hears.others (roster : List Peer) (id : Nat) : Bool :=
  roster.any fun c => c.id != id && c.attached && c.mode == .writable

@[expose]
def Hears.left (events others : Bool) (c : Peer) : List (List UInt8) :=
  if events && !others && c.attached && c.mode == .writable then [focusOut] else []

@[expose]
def Hears.said (events others : Bool) (r : Rights) : Wire.Msg → List (List UInt8)
  | .attach asked _ _ =>
    if events && !others && !r.attached && asked == .writable then [focusIn] else []
  | .detachAll => if events && r.mode == .writable && (others || r.attached) then [focusOut] else []
  | _ => []

@[expose]
def Hears.owed {V : Type}
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (events : Bool) (client? : Nat → Option Peer) (roster : List Peer)
    (m : V × Terminal.Mediation.Scan) : Event → List (List UInt8)
  | .msg id m =>
    (client? id).elim [] fun c => Hears.said events (Hears.others roster id) (Rights.of c) m
  | .malformed id | .closed id => (client? id).elim [] (Hears.left events (Hears.others roster id))
  | .ptyOut chunk =>
    if (mediate m.1 m.2 chunk).replies.isEmpty then [] else [(mediate m.1 m.2 chunk).replies]
  | _ => []

@[expose, reducible]
def HearsExactly {V S W Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Peer) (roster : S → List Peer) (screen : S → V)
    (scanner : S → Terminal.Mediation.Scan) (modes : V → Terminal.Vt.Modes)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V) : Prop :=
  ∀ (o : Origin V) (pre : List Event) (s : S),
    reach boot load step o pre = some s →
      (∀ ev : Event,
          (step s ev).2.filterMap Effect.pty? =
            if Trace.unended pre then
              Hears.owed mediate (modes (screen s)).focusEvents (client? s) (roster s)
                (screen s, scanner s) ev
            else []) ∧
        ∀ chunk : List UInt8, Effect.ptyLeads (step s (.ptyOut chunk)).2 = true

@[expose]
def Info.line (field : String × String) : List Char :=
  field.1.toList.map Terminal.Render.scrub ++ '\t' :: field.2.toList.map Terminal.Render.scrub ++
    ['\n']

@[expose]
def Info.text (record : List (String × String)) : List UInt8 :=
  (record.flatMap Info.line).flatMap String.utf8EncodeChar

@[expose]
def Info.built : List String := ["wire", "version", "build", "handoff", "renames"]

@[expose, reducible]
def InfoWhole {V S W Plan : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Peer) (record : S → List (String × String))
    (infoText : S → List UInt8) : Prop :=
  (∀ (o : Origin V) (pre : List Event) (id : Nat) (s : S),
      reach boot load step o pre = some s →
        (client? s id).isSome = true →
        if (infoText s).length ≤ Wire.infoCap then
          ∃ frames : List (List UInt8),
            (step s (.msg id .info)).2 =
                frames.map (fun p => Effect.send id (.infoReply p)) ++ [Effect.send id .done] ∧
              frames.flatten = infoText s ∧ ∀ p ∈ frames, p ≠ []
        else (step s (.msg id .info)).2 = [Effect.send id (.err Wire.infoRefusal)]) ∧
    ∀ (s : S), infoText s = Info.text (record s)

@[expose]
def Repaint.msgs {V Plan : Type} (resize : V → Nat → Nat → V) (start : V → Plan)
    (roster : List Peer) (id : Nat) :
    Peer → Bool → Nat × Nat → V → List Wire.Msg → List (Effect Plan)
  | _, _, _, _, [] => []
  | c, fresh, size, v, m :: rest =>
    match Size.ask roster c fresh size m with
    | none => []
    | some (next, c', fresh') =>
      next.toList.map (fun size => Effect.resizePty (UInt32.ofNat size.1) (UInt32.ofNat size.2)) ++
        (if !c.attached && c'.attached then
          [Effect.replay id (start (next.elim v fun size => resize v size.1 size.2))]
        else []) ++
        Repaint.msgs resize start roster id c' fresh' (next.getD size)
          (next.elim v fun size => resize v size.1 size.2) rest

@[expose]
def Repaint.owed {V Plan : Type} (resize : V → Nat → Nat → V) (start : V → Plan)
    (client? : Nat → Option Peer) (roster : List Peer) (size : Nat × Nat) (v : V) :
    Event → List (Effect Plan)
  | .msg id m =>
    match client? id with
    | none => []
    | some c => Repaint.msgs resize start roster id c false size v [m]
  | .malformed id | .closed id =>
    (Size.heir roster id size).map fun size =>
      Effect.resizePty (UInt32.ofNat size.1) (UInt32.ofNat size.2)
  | _ => []

@[expose]
def Repaint.first (c : Option Peer) : Wire.Msg → Bool
  | .attach .. => c.any (!·.attached)
  | _ => false

@[expose]
def Repaint.leads {Plan : Type} (effs : List (Effect Plan)) : Bool :=
  ((((effs.takeWhile (!·.replays)).dropWhile (·.resizes)).dropWhile (·.restarts)).dropWhile
        (·.pty? == some focusIn)).all
    (·.sizes)

@[expose]
def Repaint.sized {Plan : Type} (size : Nat × Nat) : List (Effect Plan) → Bool
  | [] => true
  | .send id (.sized cols rows) :: .replay to _ :: rest =>
    id == to && cols == UInt32.ofNat size.1 && rows == UInt32.ofNat size.2 &&
      Repaint.sized size rest
  | .send _ (.sized ..) :: _ | .replay .. :: _ => false
  | _ :: rest => Repaint.sized size rest

@[expose]
def Output.released {V : Type}
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (finish : Terminal.Mediation.Scan → List UInt8 × Terminal.Mediation.Scan)
    (m : V × Terminal.Mediation.Scan) : Event → Option (List UInt8)
  | .ptyOut chunk => some (mediate m.1 m.2 chunk).visible
  | .childExited _ | .stopped _ | .signal _ => some (finish m.2).1
  | .msg _ _ | .malformed _ => none
  | _ => some []

@[expose]
def Output.passes : Terminal.Mediation.Scan → Bool
  | .oscPass _ | .strPass _ _ => true
  | .c1 inner => Output.passes inner
  | _ => false

@[expose]
def Output.outside : Terminal.Mediation.Scan → Terminal.Mediation.Scan
  | .oscPass escSeen => .oscDrop escSeen
  | .strPass escSeen _ => .strDrop false escSeen
  | .c1 inner => .c1 (Output.outside inner)
  | s => s

@[expose]
def Output.continues {V : Type}
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (m : V × Terminal.Mediation.Scan) : Event → Bool
  | .ptyOut chunk =>
    (List.range (chunk.length + 1)).all fun k => Output.passes (mediate m.1 m.2 (chunk.take k)).scan
  | .childExited _ | .stopped _ | .signal _ => false
  | _ => true

@[expose]
def Output.joinedAfter {V : Type}
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (m : V × Terminal.Mediation.Scan) (c : Peer) : Event → Bool
  | .msg id msg => if id == c.id && Repaint.first (some c) msg then Output.passes m.2 else c.joined
  | ev => c.joined && Output.continues mediate m ev

@[expose]
def Output.Splits (bytes : List UInt8) (k : Nat) : Prop :=
  ∃ i unit,
    i < k ∧
      k < i + unit.length ∧
      unit <+: bytes.drop i ∧
      ((∃ c : Char, unit = String.utf8EncodeChar c) ∨
        ∃ p t,
          unit = [0x1B, 0x5D] ++ p ++ t ∧
            unit.length ≤ 65536 ∧
            (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) ∧ (t = [0x07] ∨ t = [0x1B, 0x5C]))

@[expose]
def Output.Frames (bytes : List UInt8) (frames : List (List UInt8)) : Prop :=
  frames.flatten = bytes ∧
    (∀ frame ∈ frames, frame ≠ [] ∧ frame.length ≤ 65536) ∧
    ∀ n, 0 < n → n < frames.length → ¬Output.Splits bytes (frames.take n).flatten.length

@[expose]
def Output.Sent {Plan : Type} (roster : List Peer) (bytes after : List UInt8)
    (effs : List (Effect Plan)) : Prop :=
  ∃ frames joined : List (List UInt8),
    effs =
        (roster.filter (·.attached)).flatMap
          (fun c =>
            (if c.joined then joined else frames).map fun frame =>
              Effect.send c.id (.output frame)) ∧
      Output.Frames bytes frames ∧ Output.Frames after joined

@[expose, reducible]
def ClientsSeeScreen {V S W Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Peer) (roster : S → List Peer) (screen : S → V)
    (scanner : S → Terminal.Mediation.Scan) (cols rows : V → Nat) (resize : V → Nat → Nat → V)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (finish : Terminal.Mediation.Scan → List UInt8 × Terminal.Mediation.Scan) (start : V → Plan)
    (screenText historyText : V → List UInt8) : Prop :=
  ∀ (o : Origin V) (pre : List Event) (s : S),
    reach boot load step o pre = some s →
      ∀ (ev : Event) (id : Nat) (m : Wire.Msg) (chunk : List UInt8),
        (step s ev).2.filter (fun e => e.resizes || e.replays) =
            (bif Trace.unended pre then
              Repaint.owed resize start (client? s) (roster s) (cols (screen s), rows (screen s))
                (screen s) ev
            else
              (Repaint.owed (fun v _ _ => v) start (client? s) (roster s)
                    (cols (screen s), rows (screen s)) (screen s) ev).filter
                (·.replays)) ∧
          (Repaint.first (client? s id) m = true → Repaint.leads (step s (.msg id m)).2 = true) ∧
          (step s (.ptyOut chunk)).2.all (fun e => e.pty?.isSome || e.isOutput) = true ∧
          (∀ bytes after,
            Output.released mediate finish (screen s, scanner s) ev = some bytes →
              Output.released mediate finish (screen s, Output.outside (scanner s)) ev =
                some after →
              Output.Sent (roster s) bytes after ((step s ev).2.filter Effect.isOutput)) ∧
          (∀ c c',
            client? s id = some c →
              client? (step s ev).1 id = some c' →
              c'.joined = Output.joinedAfter mediate (screen s, scanner s) c ev) ∧
          ((step s (.msg id m)).2.filter Effect.isOutput).all (Effect.only id) = true ∧
          ((step s (.malformed id)).2.filter Effect.isOutput).all (Effect.only id) = true ∧
          ((client? s id).any (!·.attached) = true →
            ((step s (.msg id .screen)).2.filterMap Effect.outputPayload).flatten =
              screenText (screen s)) ∧
          ((client? s id).any (!·.attached) = true →
            ((step s (.msg id .history)).2.filterMap Effect.outputPayload).flatten =
              historyText (screen s)) ∧
          ((client? s id).any (·.attached) = true →
            (∃ why, (step s (.msg id .screen)).2 = [.send id (.err why)]) ∧
              ∃ why, (step s (.msg id .history)).2 = [.send id (.err why)]) ∧
          ((client? s id).any (·.attached) = true →
            ∀ cols rows,
              (step s (.msg id (.resize cols rows))).2.all (fun e => e.resizes || e.restarts) =
                true)

@[expose, reducible]
def ClientsFollowSize {V S W Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (roster : S → List Peer) (screen : S → V) (cols rows pushes takes : V → Nat) : Prop :=
  ∀ (o : Origin V) (pre : List Event) (s : S),
    reach boot load step o pre = some s →
      ∀ ev : Event,
        Repaint.sized (cols (screen (step s ev).1), rows (screen (step s ev).1)) (step s ev).2 =
            true ∧
          (step s ev).2.filter Effect.restarts =
            bif (step s ev).2.any (·.resizes) then
              ((roster (step s ev).1).filter Peer.follows).map fun c =>
                Effect.restart c.id (pushes (screen s), takes (screen s))
            else []

@[expose, reducible]
def Bounds {V S W Plan : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (fields : S → List (String × String)) (nextTick : S → Option Nat) : Prop :=
  ∀ (o : Origin V) (pre : List Event) (s : S),
    reach boot load step o pre = some s →
      (fields s).length ≤ maxFields ∧
        (∀ ev, ∀ e ∈ (step s ev).2, e.Fits) ∧
        (∀ id m,
          Effect.OneReply id (step s (.msg id m)).2 ∧
            ((step s (.msg id m)).2.filter (·.resizes)).length ≤ 1) ∧
        ∀ now t₁,
          nextTick (trace step s [.tick now]).1 = some t₁ →
            nextTick (trace step s [.tick now, .tick t₁]).1 = none

end Linger.Session

namespace Linger.Session

structure Offloop (R W : Type) where
  running : Option R := none
  waiting : Option W := none

@[expose]
def Offloop.askOf {R W : Type} (o : Offloop R W) (w : W) : Offloop R W × Option W :=
  if o.running.isSome then ({ o with waiting := some w }, none) else (o, some w)

@[expose]
def Offloop.run {R W : Type} (ask : Offloop R W → W → Offloop R W × Option W) (start : W → R)
    (o : Offloop R W) (w : W) : Offloop R W :=
  match ask o w with
  | (o, none) => o
  | (o, some w) => { o with running := some (start w) }

inductive Offloop.Op (W : Type) where
  | ask (w : W)
  | done

@[expose]
def Offloop.Op.isDone {W : Type} : Offloop.Op W → Bool
  | .ask _ => false
  | .done => true

@[expose]
def Offloop.cycle {W : Type} (ask : Offloop W W → W → Offloop W W × Option W)
    (done : Offloop W W → Offloop W W × Option W) (o : Offloop W W × List W) (op : Offloop.Op W) :
    Offloop W W × List W :=
  match
    (match op with
    | .ask w => ask o.1 w
    | .done => done o.1) with
  | (s, none) => (s, o.2)
  | (s, some w) => ({ s with running := some w }, o.2 ++ [w])

@[expose, reducible]
def Offloop.Coalesces (ask : {R W : Type} → Offloop R W → W → Offloop R W × Option W)
    (done : {R W : Type} → Offloop R W → Offloop R W × Option W) : Prop :=
  ∀ {W : Type} (earlier : List (Offloop.Op W)) (w : W) (ends : Nat),
    (((earlier ++ (.ask w : Offloop.Op W) :: List.replicate ends .done).foldl
              (Offloop.cycle ask done) ({}, [])).2.getLast? =
          some w ∨
        ends = 0 ∧
          ((earlier ++ (.ask w : Offloop.Op W) :: List.replicate ends .done).foldl
                (Offloop.cycle ask done) ({}, [])).1.waiting =
            some w) ∧
      ∀ ops : List (Offloop.Op W),
        (ops.foldl (Offloop.cycle ask done) ({}, [])).2.length ≤
          (ops.filter Offloop.Op.isDone).length + 1

@[expose]
def Poll.timeoutOf (now : Nat) (deadlines : List Nat) : Int32 :=
  (deadlines.min?.map fun due => Int32.ofNat (min (due - now) 2147483647)).getD (-1)

inductive Pty.Mode where
  | raw
  | other
  deriving Repr, DecidableEq

inductive Spawn.Failure where
  | directory (why : String)
  | notFound (why : String)
  | notRunnable (why : String)
  deriving Repr, DecidableEq

structure Spawn.Reset where
  dispositions : Bool
  mask : Bool
  descriptors : Bool
  hugePages : Bool
  deriving Repr, DecidableEq

inductive Spawn.Descriptor where
  | terminal
  | other
  deriving Repr, DecidableEq

structure Spawn.Started where
  argv : List String
  dir : String
  ignored : Nat → Bool
  blocked : Nat → Bool
  descriptor : Nat → Option Spawn.Descriptor
  hugePages : Bool

end Linger.Session

namespace Linger.Session.Start

inductive Result where
  | started
  | held (plan : Plan)
  | failed (why : Spawn.Failure)
  deriving Repr, DecidableEq

@[expose]
def nameOf (entry : List UInt8) : List UInt8 := entry.takeWhile (· != 61)

@[expose]
def entryOf (name value : String) : List UInt8 :=
  name.toUTF8.data.toList ++ 61 :: value.toUTF8.data.toList

@[expose]
def sessionVars (version id notify : String) : List (String × String) :=
  [("LINGER_SESSION", id), ("TERM", "xterm-256color"), ("COLORTERM", "truecolor"),
    ("TERM_PROGRAM", "linger"), ("TERM_PROGRAM_VERSION", version), ("NOTIFY_SOCKET", notify)]

@[expose]
def replaced (entry : List UInt8) : Bool :=
  "LINGER_".toUTF8.data.toList.isPrefixOf (nameOf entry) ||
    ["TERM", "COLORTERM", "TERM_PROGRAM", "TERM_PROGRAM_VERSION", "NOTIFY_SOCKET"].any fun name =>
      name.toUTF8.data.toList == nameOf entry

@[expose]
def programEnv (version id notify : String) (command : List (List UInt8)) : List (List UInt8) :=
  command.filter (!replaced ·) ++ (sessionVars version id notify).map fun var => entryOf var.1 var.2

@[expose]
def valueOf (entries : List (List UInt8)) (name : String) : Option (List UInt8) :=
  entries.findSome? (name.toUTF8.data.toList ++ [61]).isPrefixOf?

@[expose]
def varOf (entries : List (List UInt8)) (name : String) : Os.Env.PathRead :=
  Os.Env.pathPolicy (valueOf entries name)

@[expose, reducible]
def Handable (entries : List (List UInt8)) : Prop := ∀ entry ∈ entries, 0 ∉ entry

@[expose]
def cleanReset : Spawn.Reset :=
  { dispositions := true, mask := true, descriptors := true, hugePages := true }

@[expose]
def metadataOf (name pid created cmd dir : String) (saved : Option String) :
    List (String × String) :=
  [("name", name), ("pid", pid), ("created", created), ("cmd", cmd), ("start_dir", dir)] ++
    ((saved.filter (· != dir)).map fun d => ("saved_dir", d)).toList

@[expose]
def handedHeader (count : Nat) : String := s!"linger-env 1 {count}"

@[expose]
def handedCap : Nat := 8 * 1024 * 1024

@[expose]
def handEnvironment (entries : List (List UInt8)) : ByteArray :=
  ((handedHeader entries.length).toUTF8.data.toList ++ 0 :: entries.flatMap (· ++ [0])).toByteArray

@[expose]
def nulEnded (parts : List (List UInt8)) (part : List UInt8) :
    List UInt8 → Option (List (List UInt8))
  | [] => if part.isEmpty then some parts.reverse else none
  | b :: rest =>
    if b = 0 then nulEnded (part.reverse :: parts) [] rest else nulEnded parts (b :: part) rest

@[expose]
def takeEnvironment (bytes : ByteArray) : Option (List (List UInt8)) :=
  match nulEnded [] [] bytes.data.toList with
  | some (header :: entries) =>
    if header = (handedHeader entries.length).toUTF8.data.toList then some entries else none
  | _ => none

inductive Handed where
  | holds (bytes : ByteArray)
  | ends (bytes : ByteArray)
  | refuses

@[expose]
def handedStep (held : ByteArray) : Option ByteArray → Handed
  | none => .refuses
  | some chunk =>
    if chunk.size = 0 then .ends held
    else if held.size + chunk.size ≤ handedCap then .holds (held ++ chunk) else .refuses

@[expose]
def Handed.polls (step : ByteArray → Option ByteArray → Handed) (held : ByteArray) :
    List (Option ByteArray) → Nat
  | [] => 0
  | seen :: rest =>
    match step held seen with
    | .holds bytes => Handed.polls step bytes rest + 1
    | _ => 1

@[expose]
def planOf (heard : Heard) (saved : Bool) : Plan :=
  match heard with
  | .live => .running
  | .ended => .ending
  | .nobody => if saved then .saved else .take

@[expose]
def expected (heard : Heard) (saved : Bool) (fails : Option Spawn.Failure) : Result :=
  if heard != .nobody || saved then .held (planOf heard saved) else fails.elim .started .failed

@[expose]
def resumeOf (heard : Heard) (saved : Bool) : Resumption :=
  match planOf heard saved with
  | .running => .running
  | .ending => .ending
  | .saved => .resume
  | .take => .missing

end Linger.Session.Start

namespace Linger.Session.Driver

abbrev Reply {Plan : Type} : Effect Plan → Type
  | .send .. | .replay .. | .close .. => Bool
  | _ => Unit

@[expose]
def success {Plan : Type} : (eff : Effect Plan) → Reply eff
  | .send .. | .replay .. | .close .. => false
  | .restart .. | .writePty .. | .resizePty .. | .stopProgram | .hangUp | .checkpoint |
    .dropCheckpoint | .finalScreen | .dropFinalScreen | .record _ | .exit | .upgrade .. => ()

@[expose]
def withState {S E F : Type} (step : S → E → S × List F) (s : S) (ev : E) : S × List (S × F) :=
  ((step s ev).1, (step s ev).2.map ((step s ev).1, ·))

inductive Handles {S Plan : Type} (step : S → Event → S × List (Effect Plan)) :
    S → List Event → List Event → Bool → Prop where
  | done (s : S) : Handles step s [] [] false
  |
  exit (s : S) (ev : Event) (rest : List Event) (asks : Effect.exit ∈ (step s ev).2) :
    Handles step s (ev :: rest) [ev] true
  |
  next (s : S) (ev : Event) (rest handled : List Event) (exits : Bool)
    (stays : Effect.exit ∉ (step s ev).2) (later : Handles step (step s ev).1 rest handled exits) :
    Handles step s (ev :: rest) (ev :: handled) exits

structure Result (S World : Type) where
  st : S
  world : World
  exiting : Bool := false

@[expose]
def feedback {Plan : Type} : (eff : Effect Plan) → Reply eff → List Event
  | .send id _, gone => if gone then [.closed id] else []
  | .replay id _, gone => if gone then [.closed id] else []
  | .close id, gone => if gone then [.closed id] else []
  | .restart .., _ | .writePty _, _ | .resizePty .., _ | .stopProgram, _ | .hangUp, _ | .checkpoint,
    _ | .dropCheckpoint, _ | .finalScreen, _ | .dropFinalScreen, _ | .record _, _ | .exit, _ |
    .upgrade .., _ => []

@[expose]
def eventDepth : Event → Nat
  | .closed _ => 0
  | _ => 1

@[expose]
def effectDepth {Plan : Type} : Effect Plan → Nat
  | .send .. | .replay .. | .close .. => 1
  | _ => 0

@[expose]
def performs {S Plan World : Type} {m : Type → Type} [Monad m]
    (execute : S → World → (eff : Effect Plan) → m (World × Reply eff)) (st : S) (world : World)
    (effs : List (Effect Plan)) : m (World × List Event) :=
  effs.foldlM
    (fun acc eff => do
      let answer ← execute st acc.1 eff
      pure (answer.1, acc.2 ++ feedback eff answer.2))
    (world, [])

@[expose]
def settle {S Plan World : Type} {m : Type → Type} [Monad m]
    (step : S → Event → S × List (Effect Plan))
    (execute : S → World → (eff : Effect Plan) → m (World × Reply eff)) (r : Result S World)
    (ev : Event) : m (Result S World) :=
  if r.exiting then pure r
  else do
    let answered ← performs execute (step r.st ev).1 r.world (step r.st ev).2
    if (step r.st ev).2.any Effect.exits then
      pure { st := (step r.st ev).1, world := answered.1, exiting := true }
    else
      (answered.2.filter (eventDepth · < eventDepth ev)).attach.foldlM
          (fun r follow => settle step execute r follow.val)
          { st := (step r.st ev).1, world := answered.1 }
termination_by eventDepth ev
decreasing_by exact of_decide_eq_true (List.mem_filter.mp follow.property).2

@[expose]
def spec {S Plan World : Type} {m : Type → Type} [Monad m]
    (step : S → Event → S × List (Effect Plan))
    (execute : S → World → (eff : Effect Plan) → m (World × Reply eff)) (r : Result S World)
    (events : List Event) : m (Result S World) := events.foldlM (settle step execute) r

end Linger.Session.Driver

namespace Linger.Session

structure Driver where
  run :
    {S Plan : Type} →
      (S → Event → S × List (Effect Plan)) →
        {m : Type → Type} →
          [Monad m] →
          {World : Type} →
          (S → World → (eff : Effect Plan) → m (World × Driver.Reply eff)) →
            Driver.Result S World → List Event → m (Driver.Result S World)

end Linger.Session

namespace Linger.Session.Driver

@[expose, reducible]
def PerformsModel (D : Driver) : Prop :=
  ∀ {S Plan : Type} (step : S → Event → S × List (Effect Plan)) {m : Type → Type} [Monad m]
    [LawfulMonad m] {World : Type}
    (execute : S → World → (eff : Effect Plan) → m (World × Reply eff)) (r : Result S World)
    (events : List Event), D.run step execute r events = spec step execute r events

end Linger.Session.Driver

namespace Linger.Session.Checkpoint

structure Ckpt (V : Type) where
  vt : V
  cwd : String
  fields : List (String × String)
  asked : Option Nat := none

@[expose]
def Decoded {V : Type} (load : ByteArray → Option (Ckpt V)) (v : V) : Prop :=
  ∃ bytes c, load bytes = some c ∧ c.vt = v

@[expose]
def importDescription (labels : List (String × String)) : List (String × String) :=
  match labels.lookup "tmux.window-title" with
  | some title => if title.isEmpty then [] else [("description", title)]
  | none => []

structure Store (V : Type) where
  save : Ckpt V → ByteArray
  load : ByteArray → Option (Ckpt V)
  within : V → Bool
  writeRecord : Record → List UInt8
  published : List UInt8 → Option Seen
  told : List (String × String) → Option (Record × Bool)
  savedRow :
    Os.Found (List UInt8) → List UInt8 → Linger.Display.Listing.Row × List (String × String)
  asked : List UInt8 → Option Nat

@[expose]
def version : Nat := 13

@[expose]
def askedSpan : Nat := 16

@[expose]
def formats : List Nat := [version]

@[expose]
def header (v : Nat) : List UInt8 := [0x4C, 0x4E, 0x47, 0x52, UInt8.ofNat v]

@[expose]
def headed (v : Nat) (bytes : List UInt8) : Bool := bytes.take (header v).length == header v

@[expose]
def foreign (bytes : List UInt8) : Option Nat :=
  ((bytes.drop 4).head?.map (·.toNat)).filter fun v => !formats.contains v && headed v bytes

structure Reference where
  format : Nat
  bytes : List UInt8
  saved : List UInt8

@[expose]
def references : List Reference :=
  [{ format := 13, bytes := Frozen.checkpoint13, saved := Frozen.checkpoint13 }]

end Linger.Session.Checkpoint

namespace Linger.Session.Handoff

structure Conn where
  fd : Nat
  owed : List UInt8
  closeBy : Option Nat
  deriving DecidableEq, Repr

structure World where
  listenFd : Nat
  ptyFd : Nat
  childPid : Nat
  signals : Nat × Nat
  locks : List Nat
  conns : List Conn
  ptyIn : List UInt8
  login : Bool
  asker : Nat
  deriving DecidableEq, Repr

@[expose]
def World.fds (w : World) : List Nat :=
  [w.listenFd, w.ptyFd, w.signals.1, w.signals.2] ++ w.locks ++ w.conns.map (·.fd)

@[expose]
def magic : List UInt8 := [0x4C, 0x4E, 0x47, 0x48]

@[expose]
def version : Nat := 17

@[expose]
def formats : List Nat := [version]

@[expose]
def header (v : Nat) : List UInt8 := magic ++ [UInt8.ofNat v]

@[expose]
def count (n : Nat) : List UInt8 :=
  if h : n < 128 then [UInt8.ofNat n] else UInt8.ofNat (128 + n % 128) :: count (n / 128)
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

@[expose]
def headed (v : Nat) (bytes : List UInt8) : Bool := bytes.take (header v).length == header v

structure Loaded where
  peers : List Peer
  snapshot : List UInt8
  scan : Terminal.Mediation.Scan
  status : Seen
  owned : Owned
  wake : Option Nat
  record : List (String × String)
  metadata : List (String × String)
  world : World
  deriving DecidableEq

structure Reference where
  format : Nat
  bytes : List UInt8
  loaded : Loaded

@[expose]
def references : List Reference :=
  [{ format := 17, bytes := Frozen.handoff17,
     loaded :=
       {
         peers :=
           [{ id := 16, cols := 80, rows := 24, attached := false, mode := .writable, seq := 0,
              waiting := false }],
         snapshot := Frozen.snapshot17, scan := .ground,
         status :=
           { progress := none, running := false, unseen := false, asks := false, askedAt := none },
         owned :=
           { title := "t17", asks := false, notice := none,
             commands := { running := none, finished := none },
             observed :=
               some
                 { nowMs := 555220279, wallS := 1798263926, login := false,
                   foreground :=
                     some { pid := 3385058, argv := ["sleep", "7474"], dir := "/usr/include" },
                   echo := some false },
             ready := false, status := none, progress := none },
         wake := some 555279757,
         record :=
           [("name", "w17"), ("pid", "3385058"), ("created", "1798263925"),
             ("cmd",
               "sh -c stty -echo; read x; printf '\\033]2;t17\\007v1\\r\\nv2\\r\\nv3'; \
                exec sleep 7474"),
             ("start_dir", "/usr/include"), ("clients", "0"), ("unseen", "false"),
             ("running", "false"), ("asks", "false"), ("behind", "0"), ("progress", "none"),
             ("cols", "6"), ("rows", "3"), ("cursorx", "2"), ("cursory", "2"), ("alt", "false"),
             ("outseq", "1"), ("savefailed", "false"), ("savelate", "false"),
             ("lastsave", "1798263925"), ("title", "t17"), ("idle", "0"), ("lastout", "1798263926"),
             ("fg", "sleep 7474"), ("fgpid", "3385058"), ("fgdir", "/usr/include"),
             ("echo", "false"), ("ready", "false"), ("started_by", "cli")],
         metadata :=
           [("name", "w17"), ("pid", "3385058"), ("created", "1798263925"),
             ("cmd",
               "sh -c stty -echo; read x; printf '\\033]2;t17\\007v1\\r\\nv2\\r\\nv3'; \
                exec sleep 7474"),
             ("start_dir", "/usr/include")],
         world :=
           { listenFd := 12, ptyFd := 17, childPid := 3385058, signals := (14, 15),
             locks := [3, 11, 13], conns := [{ fd := 16, owed := [], closeBy := none }],
             ptyIn := [], login := false, asker := 16 } } }]

end Linger.Session.Handoff

namespace Linger.Session.Upgrade

@[expose]
def formatsText : String := " ".intercalate (Handoff.formats.map toString)

@[expose]
def answerText (bytes : ByteArray) : String := (String.fromUTF8? bytes).getD ""

@[expose]
def readFormats (bytes : ByteArray) : Option (List Nat) :=
  let text := answerText bytes
  let words := (text.split Char.isWhitespace).toStringList.filter (!·.isEmpty)
  if words.isEmpty then none else words.mapM String.toNat?

@[expose]
def answerCap : Nat := 4096

@[expose]
def room (held : ByteArray) : Nat := answerCap + 1 - held.size

@[expose]
def gather (held chunk : ByteArray) : Option ByteArray :=
  if held.size + chunk.size ≤ answerCap then some (held ++ chunk) else none

end Linger.Session.Upgrade

namespace Linger.Session

@[expose]
def Event.fenceOf (id : Nat) : Event → Bool
  | .msg i .info => i == id
  | _ => false

structure Framing where
  F : Type
  start : F
  take : F → List UInt8 → F
  release : F → Nat → F × List Event
  pending : F → Nat → List Event
  holds : F → Bool
  fences : F → Nat → List (List UInt8) → F × List Event

namespace Framing

@[expose]
def run (P : Framing) (id : Nat) : P.F → List (Option (List UInt8)) → P.F × List Event
  | f, [] => (f, [])
  | f, some chunk :: ops => run P id (P.take f chunk) ops
  | f, none :: ops =>
    ((run P id (P.release f id).1 ops).1, (P.release f id).2 ++ (run P id (P.release f id).1 ops).2)

@[expose]
def Paced (P : Framing) (id perRead : Nat) : P.F → List (Option (List UInt8)) → Prop
  | _, [] => True
  | f, some chunk :: ops =>
    P.holds f = false ∧ chunk.length ≤ perRead ∧ Paced P id perRead (P.take f chunk) ops
  | f, none :: ops => Paced P id perRead (P.release f id).1 ops

end Framing

@[expose, reducible]
def FramingExact (P : Framing) (codec : Wire.Codec) : Prop :=
  (∀ (id : Nat) (ops : List (Option (List UInt8))),
      ((P.run id P.start ops).2 ++ P.pending (P.run id P.start ops).1 id =
          (codec.feed codec.start (ops.filterMap fun op => op).flatten).2.map (Event.msg id) ++
            if codec.failed (codec.feed codec.start (ops.filterMap fun op => op).flatten).1 then
              [Event.malformed id]
            else []) ∧
        (P.run id P.start ops).1 =
          (P.run id P.start
              (some
                  (Wire.after (P.run id P.start ops).2.length
                    (ops.filterMap fun op => op).flatten) ::
                if
                    (Wire.frames (ops.filterMap fun op => op).flatten).1.length <
                      (P.run id P.start ops).2.length then
                  [none]
                else [])).1) ∧
    (∀ (f : P.F) (id : Nat), (P.release f id).2.length ≤ 1) ∧
    (∀ (f : P.F) (id : Nat),
      (P.release f id).2 ++ P.pending (P.release f id).1 id = P.pending f id) ∧
    (∀ (f : P.F) (id : Nat), P.holds f = true ↔ P.pending f id ≠ []) ∧
    (∀ (f : P.F) (id : Nat), P.holds f = true → (P.release f id).2 ≠ []) ∧
    (∀ (id perRead : Nat) (ops : List (Option (List UInt8))),
      P.Paced id perRead P.start ops →
        (P.pending (P.run id P.start ops).1 id).length * 5 ≤ perRead + 9) ∧
    (∀ (f : P.F) (id : Nat) (reads : List (List UInt8)),
      (P.fences f id reads).2 =
        (P.pending (P.take f (reads.headD [])) id).takeWhile (Event.fenceOf id)) ∧
    (∀ (f : P.F) (id : Nat) (reads : List (List UInt8)),
      (P.fences f id reads).2 ++ P.pending (P.fences f id reads).1 id =
        P.pending (P.take f (reads.headD [])) id) ∧
    ∀ (id perRead : Nat) (ops : List (Option (List UInt8))) (reads : List (List UInt8)),
      P.Paced id perRead P.start ops →
        (reads.headD []).length ≤ perRead →
        (P.fences (P.run id P.start ops).1 id reads).2.length * 5 ≤ 2 * perRead + 8

end Linger.Session

namespace Linger.Session.Buf

inductive InputReach {B : Type} (empty : B) (offer : Nat → B → ByteArray → B × Bool)
    (advance : B → Nat → B) (cap : Nat) : B → Prop where
  | empty : InputReach empty offer advance cap empty
  |
  offer (b : B) (more : ByteArray) :
    InputReach empty offer advance cap b → InputReach empty offer advance cap (offer cap b more).1
  |
  advance (b : B) (n : Nat) :
    InputReach empty offer advance cap b → InputReach empty offer advance cap (advance b n)

inductive Op where
  | offer (frame : ByteArray)
  | flush (n : Nat)

@[expose]
def run {B : Type} (empty : B) (offer : Nat → B → ByteArray → B × Bool) (advance : B → Nat → B)
    (pending : B → ByteArray) (cap : Nat) (ops : List Op) : B × ByteArray × ByteArray :=
  ops.foldl
    (fun h op =>
      match op with
      | .offer frame =>
        ((offer cap h.1 frame).1, bif (offer cap h.1 frame).2 then h.2.1 else h.2.1 ++ frame, h.2.2)
      | .flush n => (advance h.1 n, h.2.1, h.2.2 ++ (pending h.1).extract 0 n))
    (empty, .empty, .empty)

structure Queue where
  B : Type
  empty : B
  offer : Nat → B → ByteArray → B × Bool
  admits : Nat → Nat → Nat → Bool
  advance : B → Nat → B
  owed : B → Nat
  pending : B → ByteArray

@[expose, reducible]
def QueueExact (Q : Queue) (reads : Pty.Mode → ByteArray → ByteArray) : Prop :=
  ∀ (cap : Nat) (ops : List Op) (frame : ByteArray),
    reads .raw (run Q.empty Q.offer Q.advance Q.pending cap ops).2.2 ++
          Q.pending (run Q.empty Q.offer Q.advance Q.pending cap ops).1 =
        (run Q.empty Q.offer Q.advance Q.pending cap ops).2.1 ∧
      ((Q.offer cap (run Q.empty Q.offer Q.advance Q.pending cap ops).1 frame).2 = true ↔
        cap < Q.owed (run Q.empty Q.offer Q.advance Q.pending cap ops).1 + frame.size) ∧
      (∀ owed size, Q.admits cap owed size = true ↔ owed + size ≤ cap) ∧
      Q.owed (run Q.empty Q.offer Q.advance Q.pending cap ops).1 =
        (Q.pending (run Q.empty Q.offer Q.advance Q.pending cap ops).1).size ∧
      Q.owed (run Q.empty Q.offer Q.advance Q.pending cap ops).1 ≤ cap

end Linger.Session.Buf

namespace Linger.Session

inductive Outbox.Held (Plan : Type) where
  | frame (bytes : ByteArray) (shown : Bool)
  | repaint (plan : Plan) (begun : Bool)
  | restart (since : Option (Nat × Nat))
  | mark (counts : Nat × Nat) (time : Nat)

namespace Outbox.Held

variable {Plan : Type}

@[expose]
def drops : Held Plan → Bool
  | .frame _ shown => shown
  | .repaint _ begun => !begun
  | .restart _ | .mark _ _ => true

@[expose]
def starts : Held Plan → Bool
  | .frame _ _ => false
  | .repaint _ begun => !begun
  | .restart _ | .mark _ _ => true

@[expose]
def restarts : Held Plan → Bool
  | .restart _ => true
  | _ => false

@[expose]
def marks : Held Plan → Bool
  | .mark _ _ => true
  | _ => false

@[expose]
def since : Held Plan → Option (Nat × Nat)
  | .mark counts _ => some counts
  | .restart since => since
  | _ => none

@[expose]
def weight : Held Plan → Nat
  | .frame bytes _ => bytes.size
  | _ => 0

@[expose]
def shownWeight : Held Plan → Nat
  | .frame bytes true => bytes.size
  | _ => 0

@[expose]
def keptWeight : Held Plan → Nat
  | .frame bytes false => bytes.size
  | _ => 0

@[expose]
def place (x : Held Plan) (held : List (Held Plan)) : List (Held Plan) :=
  held.takeWhile (!·.drops) ++ x :: (held.dropWhile (!·.drops)).filter (!·.drops)

end Outbox.Held

@[expose]
def Outbox.output : Wire.Msg → Bool
  | .output _ => true
  | _ => false

@[expose]
def Outbox.hold {Plan : Type} (frame : ByteArray) (shown : Bool) (held : List (Outbox.Held Plan)) :
    List (Outbox.Held Plan) :=
  if shown && held.any Outbox.Held.restarts then held else held ++ [.frame frame shown]

@[expose]
def Outbox.restartAt {Plan : Type} (held : List (Outbox.Held Plan)) : List (Outbox.Held Plan) :=
  held.takeWhile (!·.starts) ++
    .restart ((held.dropWhile (!·.starts)).head?.bind Outbox.Held.since) ::
      (held.dropWhile (!·.starts)).filter (!·.drops)

structure Outbox.Limits where
  cap : Nat
  redraw : Nat
  staleMs : Nat

@[expose]
def Outbox.limits : Outbox.Limits := { cap := 4194304, redraw := 262144, staleMs := 1000 }

@[expose]
def Outbox.oldest {Plan : Type} (owes : Bool) : List (Outbox.Held Plan) → Option Nat
  | [] => none
  | .mark _ time :: rest => if owes then some time else Outbox.oldest false rest
  | _ :: rest => Outbox.oldest true rest

@[expose]
def Outbox.behind (limits : Outbox.Limits) (now owed : Nat) (oldest : Option Nat) : Bool :=
  decide (limits.cap < owed) ||
    decide (limits.redraw < owed) && decide (oldest.getD now + limits.staleMs ≤ now)

@[expose]
def Outbox.marked {Plan : Type} (behind : Bool) (now : Nat) (counts : Nat × Nat)
    (held : List (Outbox.Held Plan)) : List (Outbox.Held Plan) :=
  if held.any Outbox.Held.restarts then held
  else
    if behind then Outbox.restartAt (held ++ [.mark counts now])
    else if held.getLast?.any Outbox.Held.marks then held else held ++ [.mark counts now]

@[expose]
def Outbox.restarted {Plan : Type} (since : Nat × Nat) (held : List (Outbox.Held Plan)) :
    List (Outbox.Held Plan) :=
  if held.any Outbox.Held.restarts then held else held ++ [.restart (some since)]

@[expose]
def Outbox.count {V : Type} (pushes takes : V → Nat) (v : V) : Nat × Nat := (pushes v, takes v)

@[expose]
def Outbox.missed {V R : Type} (pushes takes : V → Nat) (history : V → Array R) (since : Nat × Nat)
    (v : V) : Wire.Msg :=
  .missed (pushes v - since.1)
    (if takes v = since.2 then min (history v).size (pushes v - since.1) else 0)

@[expose]
def Outbox.sized {V : Type} (cols rows : V → Nat) (v : V) : Wire.Msg :=
  .sized (UInt32.ofNat (cols v)) (UInt32.ofNat (rows v))

@[expose]
def Outbox.told {V : Type} (codec : Wire.Codec) (sized : V → Wire.Msg)
    (missed : Nat × Nat → V → Wire.Msg) (since : Option (Nat × Nat)) (v : V) : List UInt8 :=
  since.elim [] (fun counts => codec.encode (missed counts v)) ++ codec.encode (sized v)

@[expose]
def Outbox.commit {V Plan : Type} (codec : Wire.Codec) (start : V → Plan) (count : V → Nat × Nat)
    (sized : V → Wire.Msg) (missed : Nat × Nat → V → Wire.Msg)
    (step : Plan → Option (List UInt8 × Plan)) (now : Nat) (at? : Option V) :
    List (Outbox.Held Plan) → Option (ByteArray × List (Outbox.Held Plan))
  | [] => none
  | .frame bytes _ :: rest => some (bytes, rest)
  | .mark _ _ :: rest => Outbox.commit codec start count sized missed step now at? rest
  | .repaint plan _ :: rest =>
    match step plan with
    | none => some (.empty, rest)
    | some (chunk, next) =>
      some
        (if chunk.isEmpty then .empty else ByteArray.mk (codec.encode (.output chunk)).toArray,
          .repaint next true :: rest)
  | .restart since :: rest =>
    match at? with
    | none => none
    | some v =>
      match step (start v) with
      | none =>
        some
          (ByteArray.mk (Outbox.told codec sized missed since v).toArray,
            .mark (count v) now :: rest)
      | some (chunk, next) =>
        some
          (ByteArray.mk
              (Outbox.told codec sized missed since v ++
                  if chunk.isEmpty then [] else codec.encode (.output chunk)).toArray,
            .repaint next true :: .mark (count v) now :: rest)

structure Outbox (V Plan : Type) where
  O : Type
  owing : ByteArray → Bool → O
  send : Nat → O → Wire.Msg → Option O
  repaint : O → Plan → O
  mark : Outbox.Limits → Nat → O → V → O
  restart : O → Nat × Nat → O
  fill : Nat → Option V → (Plan → Option (List UInt8 × Plan)) → O → Option O
  advance : O → Nat → O
  pending : O → ByteArray
  busy : O → Bool
  ready : Option V → O → Bool
  reads : Nat → O → Bool
  held : O → List (Outbox.Held Plan)
  shows : O → Bool

inductive Outbox.Op (V Plan : Type) where
  | send (m : Wire.Msg)
  | repaint (plan : Plan)
  | mark (now : Nat) (v : V)
  | restart (since : Nat × Nat)
  | fill (now : Nat) (at? : Option V) (step : Plan → Option (List UInt8 × Plan))
  | write (n : Nat)

@[expose]
def Outbox.reach {V Plan : Type} (X : Outbox V Plan) (limits : Outbox.Limits) :
    X.O → List (Outbox.Op V Plan) → Option X.O
  | o, [] => some o
  | o, .send m :: ops => (X.send limits.cap o m).bind fun o' => Outbox.reach X limits o' ops
  | o, .repaint plan :: ops => Outbox.reach X limits (X.repaint o plan) ops
  | o, .mark now v :: ops => Outbox.reach X limits (X.mark limits now o v) ops
  | o, .restart since :: ops => Outbox.reach X limits (X.restart o since) ops
  | o, .fill now at? step :: ops => Outbox.reach X limits ((X.fill now at? step o).getD o) ops
  | o, .write n :: ops => Outbox.reach X limits (X.advance o n) ops

@[expose]
def Outbox.owed {V Plan : Type} (X : Outbox V Plan) (o : X.O) : Nat :=
  (X.pending o).size + ((X.held o).map Outbox.Held.weight).sum

@[expose]
def Outbox.burst {V Plan : Type} (codec : Wire.Codec) (run : Nat) : List (Outbox.Op V Plan) → Nat
  | [] => run
  | .send m :: ops =>
    Outbox.burst codec (run + if Outbox.output m then (codec.encode m).length else 0) ops
  | .mark _ _ :: ops => max run (Outbox.burst codec 0 ops)
  | _ :: ops => Outbox.burst codec run ops

@[expose, reducible]
def Outbox.Exact {V Plan R : Type} (X : Outbox V Plan) (codec : Wire.Codec) (start : V → Plan)
    (cols rows pushes takes : V → Nat) (history : V → Array R) : Prop :=
  (∀ (debt : ByteArray) (shows : Bool),
      X.pending (X.owing debt shows) = debt ∧
        X.held (X.owing debt shows) = [] ∧ X.shows (X.owing debt shows) = shows) ∧
    ∀ (limits : Outbox.Limits) (debt : ByteArray) (shows : Bool) (ops : List (Outbox.Op V Plan))
      (o : X.O),
      Outbox.reach X limits (X.owing debt shows) ops = some o →
        (∀ m : Wire.Msg,
            ∃ o',
              X.send limits.cap o m = some o' ∧
                X.pending o' = X.pending o ∧
                X.shows o' = X.shows o ∧
                X.held o' =
                  Outbox.hold (ByteArray.mk (codec.encode m).toArray) (X.shows o && Outbox.output m)
                    (X.held o)) ∧
          (∀ plan : Plan,
            X.pending (X.repaint o plan) = X.pending o ∧
              X.shows (X.repaint o plan) = true ∧
              X.held (X.repaint o plan) = Outbox.Held.place (.repaint plan false) (X.held o)) ∧
          (∀ (now : Nat) (v : V),
            X.pending (X.mark limits now o v) = X.pending o ∧
              X.shows (X.mark limits now o v) = X.shows o ∧
              X.held (X.mark limits now o v) =
                if X.shows o = true then
                  Outbox.marked
                    (Outbox.behind limits now (Outbox.owed X o)
                      (Outbox.oldest (!(X.pending o).isEmpty) (X.held o)))
                    now (Outbox.count pushes takes v) (X.held o)
                else X.held o) ∧
          (∀ since : Nat × Nat,
            X.pending (X.restart o since) = X.pending o ∧
              X.shows (X.restart o since) = X.shows o ∧
              X.held (X.restart o since) =
                if X.shows o = true then Outbox.restarted since (X.held o) else X.held o) ∧
          (∀ (now : Nat) (at? : Option V) (step : Plan → Option (List UInt8 × Plan)),
            (X.fill now at? step o).map (fun o' => (X.pending o', X.shows o', X.held o')) =
              (if (X.pending o).isEmpty = true then
                    Outbox.commit codec start (Outbox.count pushes takes) (Outbox.sized cols rows)
                      (Outbox.missed pushes takes history) step now at? (X.held o)
                  else none).map
                fun c => (c.1, X.shows o, c.2)) ∧
          (∀ n : Nat,
            X.pending (X.advance o n) = (X.pending o).extract n (X.pending o).size ∧
              X.shows (X.advance o n) = X.shows o ∧ X.held (X.advance o n) = X.held o) ∧
          X.busy o = (!(X.pending o).isEmpty || (X.held o).any (!·.marks)) ∧
          (∀ (now : Nat) (at? : Option V) (step : Plan → Option (List UInt8 × Plan)),
            X.ready at? o = (!(X.pending o).isEmpty || (X.fill now at? step o).isSome)) ∧
          X.reads limits.cap o = decide (((X.held o).map Outbox.Held.keptWeight).sum ≤ limits.cap) ∧
          ((X.held o).map Outbox.Held.shownWeight).sum ≤ limits.cap + Outbox.burst codec 0 ops

@[expose, reducible]
def Outbox.InTime {V Plan : Type} (X : Outbox V Plan) : Prop :=
  ∀ (debt : ByteArray) (shows : Bool) (ops : List (Outbox.Op V Plan)) (o : X.O) (now : Nat) (v : V),
    Outbox.reach X Outbox.limits (X.owing debt shows) ops = some o →
      X.shows o = true →
      (X.held (X.mark Outbox.limits now o v)).any Outbox.Held.restarts = true ∨
        Outbox.owed X (X.mark Outbox.limits now o v) ≤ Outbox.limits.redraw ∨
        ∀ time : Nat,
          Outbox.oldest (!(X.pending o).isEmpty) (X.held (X.mark Outbox.limits now o v)) =
              some time →
            now < time + Outbox.limits.staleMs

end Linger.Session

namespace Linger.Session

@[expose]
def listensOf (dir id : String) : List Os.Listen.Endpoint :=
  [.unix (dir ++ "/" ++ id ++ ".sock") true, .unix (dir ++ "/" ++ id ++ ".keys") true,
    .unix (dir ++ "/" ++ id ++ ".notify") false]

@[expose]
def stopSignals : List UInt8 := [1, 2, 3, 15]

@[expose]
def stopOf (bytes : List UInt8) : Option (UInt8 × Bool) :=
  (bytes.find? stopSignals.contains).map fun signal =>
    (signal, !(bytes.takeWhile (!stopSignals.contains ·)).contains 0)

@[expose]
def endOfRound (stop : Option (UInt8 × Bool)) (ended : List Event) : Bool × List Event :=
  (!ended.isEmpty || stop.isSome,
    match stop with
    | some (signal, true) => .signal signal :: ended
    | some (signal, false) => ended ++ [.signal signal]
    | none => ended)

structure Told where
  piped : Bool
  carried : Bool
  closed : Bool

@[expose]
def asksOf (t : Told) : Bool := !t.piped || t.carried || t.closed

@[expose]
def claimWaitMs : Nat := Os.hangMs

@[expose]
def probeMs : Nat := Os.hangMs

@[expose]
def replyMs : Nat := Os.hangMs

@[expose]
def knockMs : Nat := 1000

@[expose]
def knockDoublings : Nat := 6

@[expose]
def knocksOf (knocked : Nat) : Nat := knockMs * 2 ^ min knocked knockDoublings

@[expose]
def handedWaitMs : Nat := Os.hangMs

@[expose]
def drainTimeoutMs : Nat := Os.hangMs

namespace Disk

@[expose]
def lateMs : Nat := 5000

@[expose]
def marginMs : Nat := Session.replyMs

inductive Kind where
  | checkpoint
  | record
  | final
  | log
  deriving Repr, DecidableEq

@[expose]
def kinds : List Kind := [.checkpoint, .record, .final, .log]

inductive Fence where
  | begin
  | release
  | exit
  deriving Repr, DecidableEq

@[expose]
def waitsFor : Fence → Kind → Bool
  | .begin, .record => true
  | .begin, .final => true
  | .begin, _ => false
  | .release, .log => false
  | .release, _ => true
  | .exit, _ => true

@[expose]
def flushes : Fence → Kind → Bool
  | .begin, _ => false
  | .exit, _ => false
  | .release, .log => false
  | .release, _ => true

inductive Stands where
  | running
  | landed
  | failed
  deriving Repr, DecidableEq

@[expose]
def inFlight (f : Fence) (w : Kind → Stands) : Nat :=
  kinds.countP fun k => waitsFor f k && w k == .running

@[expose]
def anyFailed (f : Fence) (w : Kind → Stands) : Bool :=
  kinds.any fun k => waitsFor f k && w k == .failed

@[expose]
def survives : Fence → Bool
  | .begin => false
  | .release => true
  | .exit => true

@[expose]
def decides (f : Fence) (w : Kind → Stands) : Option Bool :=
  if inFlight f w = 0 then some (survives f || !anyFailed f w) else none

@[expose]
def undoes : Fence → Kind → Bool
  | .begin, .record => true
  | .begin, .final => true
  | _, _ => false

@[expose]
def left (back : Kind → Bool) (w : Kind → Stands) (before writes : Kind → Option (List UInt8))
    (k : Kind) : Option (List UInt8) :=
  if w k = .landed ∧ back k = false then writes k else before k

end Disk

namespace Loop

inductive Call where
  | write (k : Disk.Kind)
  | refresh
  | name
  | look
  | probe
  deriving Repr, DecidableEq

inductive Writer where
  | disk
  | log
  | look
  | probe
  deriving Repr, DecidableEq

@[expose]
def Call.writer : Call → Writer
  | .write .log => .log
  | .write _ => .disk
  | .refresh => .disk
  | .name => .log
  | .look => .look
  | .probe => .probe

inductive Await where
  | never
  | upTo (ms : Nat)
  deriving Repr, DecidableEq

@[expose]
def lookMs : Nat := 100

structure Lines (L : Type) where
  queue : List (Nat × L) := []
  dropped : Nat := 0

inductive Entry (L : Type) where
  | line (l : L)
  | dropped (n : Nat)
  deriving Repr, DecidableEq

inductive LineOp (L : Type) where
  | offer (l : L)
  | take
  deriving Repr, DecidableEq

@[expose]
def logCap : Nat := 262144

end Loop

structure Process where
  stop : Bool → Stop.Ask
  programEnd : Bool → Outcome → Event
  drainTimeoutMs : Nat
  pollTimeout : Nat → List Nat → Int32
  stopOf : List UInt8 → Option (UInt8 × Bool)
  asks : Told → Bool
  endOfRound : Option (UInt8 × Bool) → List Event → Bool × List Event
  failedNapMs : Nat
  failedNapCapMs : Nat
  failedLogMs : Nat
  failedForMs : Option Nat
  ask : {R W : Type} → Offloop R W → W → Offloop R W × Option W
  done : {R W : Type} → Offloop R W → Offloop R W × Option W
  heard : Start.Look → Option Start.Heard
  unreached : Os.Connect.Failure → Start.Look
  result : Start.Heard → Bool → Option Spawn.Failure → Start.Result
  resumes : Start.Heard → Bool → Start.Resumption
  saved : Os.Found Unit → Option Bool
  firstSave : Names.Call
  programOf : String → List String → String × Array String
  runs : Bool → Bool
  begins : Bool → Bool
  answer : Bool → Option Bool → Start.Answer
  keeps : Bool → Bool
  programEnv : String → String → List (List UInt8) → List (List UInt8)
  handEnvironment : List (List UInt8) → ByteArray
  takeEnvironment : ByteArray → Option (List (List UInt8))
  varOf : List (List UInt8) → String → Os.Env.PathRead
  handedCap : Nat
  handedStep : ByteArray → Option ByteArray → Start.Handed
  handedWaitMs : Nat
  reset : Spawn.Reset
  failureStatus : Spawn.Failure → UInt8
  unsaved : Linger.Os.Answer
  metadata : String → String → String → String → String → Option String → List (String × String)
  started : String → List (String × String)
  kept : Handoff.World → List Nat
  proceeds : Option (List Nat) → Bool
  formatsText : String
  readFormats : ByteArray → Option (List Nat)
  answerCap : Nat
  room : ByteArray → Nat
  gather : ByteArray → ByteArray → Option ByteArray
  listens : String → String → List Os.Listen.Endpoint
  refreshMs : Nat
  refreshDue : Option Nat → Nat → Bool
  refreshed : String → String → String → List String
  claimWaitMs : Nat
  probeMs : Nat
  replyMs : Nat
  knocks : Nat → Nat
  again : Start.Look → Bool
  admits : Nat → Nat
  lets : List Peer → List Nat
  lateMs : Nat
  fenceDecides : Disk.Fence → (Disk.Kind → Disk.Stands) → Option Bool
  putsBack : Disk.Fence → Bool → Disk.Kind → Bool
  fenceFlushes : Disk.Fence → Disk.Kind → Bool
  writers : List Loop.Writer
  restartAfter : Option Nat → Nat
  callOn : Loop.Call → Option Loop.Writer
  awaits : Loop.Call → Loop.Await
  logCap : Nat
  offer : {L : Type} → (L → Nat) → Loop.Lines L → L → Loop.Lines L
  take : {L : Type} → Loop.Lines L → Option (List (Loop.Entry L) × Loop.Lines L)

namespace Failures

@[expose]
def napMs : Nat := 100

@[expose]
def napCapMs : Nat := 1000

@[expose]
def logMs : Nat := 60000

@[expose]
def nap (P : Process) : Option Nat → Nat
  | none => P.failedNapMs
  | some before => min P.failedNapCapMs (2 * before)

@[expose]
def soonMs : Nat := 10000

@[expose]
def soon (started now : Nat) : Bool := decide (now < started + soonMs)

@[expose]
def tells (P : Process) (last : Option Nat) (now : Nat) : Bool := last.all (· + P.failedLogMs ≤ now)

@[expose]
def givesUp (P : Process) (since now : Nat) : Bool := P.failedForMs.any (since + · ≤ now)

@[expose, reducible]
def Survived (P : Process) : Prop :=
  P.failedNapMs = napMs ∧ P.failedNapCapMs = napCapMs ∧ P.failedLogMs = logMs ∧ P.failedForMs = none

end Failures

namespace Disk

@[expose, reducible]
def LastWriteDecides (P : Process) : Prop := ∀ f w, P.fenceDecides f w = decides f w

@[expose, reducible]
def RefusedLeavesNothing (P : Process) : Prop :=
  ∀ (f : Fence) (ahead : Bool) (w : Kind → Stands) (before writes : Kind → Option (List UInt8))
    (k : Kind),
    left (P.putsBack f ahead) w before writes k =
      if w k = .landed ∧ (ahead = true ∨ undoes f k = false) then writes k else before k

@[expose, reducible]
def FlushesFollow (P : Process) : Prop := P.fenceFlushes = flushes

end Disk

namespace Loop

@[expose]
def awaitsOf : Call → Await
  | .look => .upTo lookMs
  | _ => .never

@[expose, reducible]
def OffDisk (P : Process) : Prop :=
  (∀ c : Call, ∃ w ∈ P.writers, P.callOn c = some w) ∧
    (∀ c c' : Call, c.writer ≠ c'.writer → P.callOn c ≠ P.callOn c') ∧
    (∀ c : Call, P.awaits c = awaitsOf c) ∧ P.restartAfter = Failures.nap P

@[expose]
def Lines.bytes {L : Type} (size : L → Nat) (q : Lines L) : Nat :=
  (q.queue.map fun e => size e.2).sum

@[expose]
def lineStep (P : Process) {L : Type} (size : L → Nat) (s : Lines L × List (Entry L)) :
    LineOp L → Lines L × List (Entry L)
  | .offer l => (P.offer size s.1 l, s.2)
  | .take =>
    match P.take s.1 with
    | some (written, q) => (q, s.2 ++ written)
    | none => s

@[expose]
def runLines (P : Process) {L : Type} (size : L → Nat) (ops : List (LineOp L)) :
    Lines L × List (Entry L) := ops.foldl (lineStep P size) ({}, [])

@[expose]
def offered {L : Type} (ops : List (LineOp L)) : List L :=
  ops.filterMap fun
    | .offer l => some l
    | .take => none

@[expose]
def keptStep {L : Type} (cap : Nat) (size : L → Nat) (s : List Nat × List Bool) :
    LineOp L → List Nat × List Bool
  | .offer l =>
    if s.1.sum + size l ≤ cap then (s.1 ++ [size l], s.2 ++ [true]) else (s.1, s.2 ++ [false])
  | .take => (s.1.drop 1, s.2)

@[expose]
def keptOf {L : Type} (cap : Nat) (size : L → Nat) (ops : List (LineOp L)) : List Bool :=
  (ops.foldl (keptStep cap size) ([], [])).2

@[expose]
def tallyStep {L : Type} (s : List (Nat × L) × Nat) : Entry L → List (Nat × L) × Nat
  | .line l => (s.1 ++ [(s.2, l)], 0)
  | .dropped n => (s.1, s.2 + n)

@[expose]
def tally {L : Type} (entries : List (Entry L)) : List (Nat × L) × Nat :=
  entries.foldl tallyStep ([], 0)

@[expose]
def told {L : Type} (lines : List L) (kept : List Bool) : List (Entry L) :=
  (lines.zip kept).map fun p => if p.2 then Entry.line p.1 else Entry.dropped 1

@[expose, reducible]
def LinesTold (P : Process) : Prop :=
  P.logCap = logCap ∧
    ∀ {L : Type} (size : L → Nat) (ops : List (LineOp L)),
      (runLines P size ops).1.bytes size ≤ P.logCap ∧
        Entry.dropped 0 ∉ (runLines P size ops).2 ∧
        tally (runLines P size (ops ++ List.replicate (ops.length + 1) LineOp.take)).2 =
          tally (told (offered ops) (keptOf P.logCap size ops))

end Loop

end Linger.Session

namespace Linger.Session.Start

@[expose, reducible]
def RunsWhatWasAsked (P : Process) : Prop :=
  (∀ shell argv, P.programOf shell argv = (argv.headD shell, (argv.drop 1).toArray)) ∧
    P.reset = cleanReset ∧
    (∀ name pid created cmd dir saved,
      P.metadata name pid created cmd dir saved = metadataOf name pid created cmd dir saved) ∧
    (∀ who, P.started who = [("started_by", who)]) ∧
    P.handEnvironment = handEnvironment ∧
    P.takeEnvironment = takeEnvironment ∧
    (∀ entries, Handable entries → P.takeEnvironment (P.handEnvironment entries) = some entries) ∧
    ∀ bytes entries, P.takeEnvironment bytes = some entries → P.handEnvironment entries = bytes

@[expose, reducible]
def EnvironmentExact (version : String) (listed : List (List UInt8) → List (List UInt8))
    (P : Process) : Prop :=
  P.programEnv = programEnv version ∧
    (∀ id notify entries,
      Handable entries →
        0 ∉ id.toUTF8.data.toList →
        0 ∉ notify.toUTF8.data.toList →
        listed (P.programEnv id notify entries) = programEnv version id notify entries) ∧
    ∀ id notify entries,
      Handable entries →
        0 ∉ id.toUTF8.data.toList →
        0 ∉ notify.toUTF8.data.toList →
        (P.takeEnvironment (P.handEnvironment entries)).map
            (fun taken => listed (P.programEnv id notify taken)) =
          some (programEnv version id notify entries)

@[expose, reducible]
def ToldOnce (P : Process) : Prop := ∀ taken, P.keeps taken = !taken

@[expose, reducible]
def KeepsSaved (P : Process)
    (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)) :
    Prop :=
  P.saved .missing = some false ∧
    P.saved (.found ()) = some true ∧
    (∀ why, P.saved (.failed why) = none) ∧
    ∀ names tmp path, (names path).isSome → Names.Call.run placed P.firstSave names tmp path = none

end Linger.Session.Start

namespace Linger.Session.Cleaner

structure Entry where
  newest : Nat
  emptyDirectory : Bool
  deriving Repr, DecidableEq

-- \cite{xdg-basedir, systemd-tmpfiles}
@[expose]
def leastAge : Nat := 6 * 60 * 60

end Linger.Session.Cleaner

namespace Linger.Session.Refresh

@[expose]
def filesOf (sockets state id : String) : List String :=
  [sockets ++ "/" ++ id ++ ".sock", sockets ++ "/" ++ id ++ ".keys",
    sockets ++ "/" ++ id ++ ".notify", sockets ++ "/" ++ id ++ ".lock",
    state ++ "/.locks/" ++ id ++ ".lock", state ++ "/.locks/" ++ id ++ ".daemon"]

@[expose]
def dueOf (refreshMs : Nat) (last : Option Nat) (now : Nat) : Bool := last.all (· + refreshMs ≤ now)

@[expose, reducible]
def Outlasts (removes : Nat → Cleaner.Entry → Bool) (P : Process) : Prop :=
  (∀ sockets state id, P.refreshed sockets state id = filesOf sockets state id) ∧
    (∀ last now, P.refreshDue last now = dueOf P.refreshMs last now) ∧
    (∀ now last deadlines,
      last + P.refreshMs ∈ deadlines →
        0 ≤ (P.pollTimeout now deadlines).toInt ∧
          (P.pollTimeout now deadlines).toInt ≤ ((last + P.refreshMs - now : Nat) : Int)) ∧
    ∀ now (e : Cleaner.Entry),
      e.emptyDirectory = false →
        now * 1000 < e.newest * 1000 + P.refreshMs + 1000 → removes now e = false

end Linger.Session.Refresh

namespace Linger.Session

structure Saves where
  failed : Bool := false
  late : Bool := false
  landed : Option Nat := none
  deriving DecidableEq, Repr

@[expose]
def Saves.hear (v : Saves) : Event → Saves
  | .checkpointFailed =>
    { v with
      failed := true, late := false }
  | .checkpointSaved wallS => { failed := false, late := false, landed := some wallS }
  | .checkpointLate => { v with late := true }
  | _ => v

@[expose]
def Saves.keys : List String := ["savefailed", "savelate", "lastsave"]

@[expose]
def Saves.fields (v : Saves) : List (String × String) :=
  [("savefailed", toString v.failed), ("savelate", toString v.late)] ++
    v.landed.toList.map fun wallS => ("lastsave", toString wallS)

@[expose]
def Saves.flags (v : Saves) : Bool × Bool := (v.failed, v.late)

@[expose]
def Effect.savesTo {Plan : Type} (id : Nat) : Effect Plan → Option (Bool × Bool)
  | .send to (.saving failed late) => if to = id then some (failed, late) else none
  | _ => none

structure Machine (V Plan : Type) where
  State : Type
  boot : V → List (String × String) → List (String × String) → State
  load : List UInt8 → Option (State × Handoff.World)
  step : State → Event → State × List (Effect Plan)
  peers : State → List Peer
  snapshot : State → Checkpoint.Ckpt V
  scan : State → Terminal.Mediation.Scan
  status : State → Seen
  owned : State → Owned
  saves : State → Saves
  wake : State → Option Nat
  record : State → List (String × String)
  metadata : State → List (String × String)
  infoText : State → List UInt8
  outcomeFields : Outcome → List (String × String)
  endingFields : Ending → List (String × String)
  bootVt : Option V → V
  save : State → Handoff.World → Option (List UInt8)
  pack : State → Handoff.World → Option ByteArray
  unpack : ByteArray → Option (State × Handoff.World)

namespace Machine

@[expose, reducible]
def reach {V Plan : Type} (M : Machine V Plan) (o : Origin V) (pre : List Event) :
    Option M.State := Session.reach M.boot M.load M.step o pre

@[expose, reducible]
def start {V Plan : Type} (M : Machine V Plan) (o : Origin V) : Option M.State :=
  o.start M.boot M.load

@[expose, reducible]
def screen {V Plan : Type} (M : Machine V Plan) (s : M.State) : V := (M.snapshot s).vt

@[expose, reducible]
def own {V Plan : Type} (M : Machine V Plan) (s : M.State) : List (String × String) :=
  (M.snapshot s).fields

@[expose, reducible]
def cwd {V Plan : Type} (M : Machine V Plan) (s : M.State) : String := (M.snapshot s).cwd

@[expose, reducible]
def client? {V Plan : Type} (M : Machine V Plan) (s : M.State) (id : Nat) : Option Peer :=
  (M.peers s).find? (·.id == id)

@[expose, reducible]
def loaded {V Plan : Type} (M : Machine V Plan) (store : Checkpoint.Store V) (bytes : List UInt8) :
    Option Handoff.Loaded :=
  (M.load bytes).map fun r =>
    { peers := M.peers r.1, snapshot := (store.save (M.snapshot r.1)).data.toList,
      scan := M.scan r.1, status := M.status r.1, owned := M.owned r.1, wake := M.wake r.1,
      record := (M.record r.1).filter fun field => !Info.built.contains field.1,
      metadata := M.metadata r.1, world := r.2 }

end Machine

@[expose, reducible]
def SavesTold.of {V Plan : Type} (M : Machine V Plan) : Prop :=
  (∀ (vt : V) (fields metadata : List (String × String)),
      M.saves (M.boot vt fields metadata) = {}) ∧
    ∀ (o : Origin V) (pre : List Event) (s : M.State),
      M.reach o pre = some s →
        (∃ rest,
            M.record s = M.metadata s ++ rest ∧
              rest.filter (fun kv => Saves.keys.contains kv.1) = (M.saves s).fields) ∧
          ∀ ev, M.saves (M.step s ev).1 = (M.saves s).hear ev

@[expose, reducible]
def SavesShown.of {V Plan : Type} (M : Machine V Plan) : Prop :=
  ∀ (o : Origin V) (pre : List Event) (s : M.State),
    M.reach o pre = some s →
      ∀ (ev : Event) (id : Nat),
        (M.step s ev).2.filterMap (Effect.savesTo id) =
          if
              Trace.unended pre = true ∧
                (M.client? (M.step s ev).1 id).any (·.attached) = true ∧
                ((M.client? s id).any (·.attached) = false ∨
                  (M.saves (M.step s ev).1).flags ≠ (M.saves s).flags) then
            [(M.saves (M.step s ev).1).flags]
          else []

@[expose, reducible]
def ScreenIsOutput.of {V Plan : Type} (M : Machine V Plan) (feed : V → List UInt8 → V)
    (resize : V → Nat → Nat → V)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V) : Prop :=
  ScreenIsOutput M.boot M.load M.step M.screen M.scan feed resize mediate

@[expose, reducible]
def HearsExactly.of {V Plan : Type} (M : Machine V Plan) (modes : V → Terminal.Vt.Modes)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V) : Prop :=
  HearsExactly M.boot M.load M.step M.client? M.peers M.screen M.scan modes mediate

@[expose, reducible]
def InfoWhole.of {V Plan : Type} (M : Machine V Plan) : Prop :=
  InfoWhole M.boot M.load M.step M.client? M.record M.infoText

@[expose, reducible]
def ClientsSeeScreen.of {V Plan : Type} (M : Machine V Plan) (cols rows : V → Nat)
    (resize : V → Nat → Nat → V)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (finish : Terminal.Mediation.Scan → List UInt8 × Terminal.Mediation.Scan) (start : V → Plan)
    (screenText historyText : V → List UInt8) : Prop :=
  ClientsSeeScreen M.boot M.load M.step M.client? M.peers M.screen M.scan cols rows resize mediate
    finish start screenText historyText

@[expose, reducible]
def ClientsFollowSize.of {V Plan : Type} (M : Machine V Plan) (cols rows pushes takes : V → Nat) :
    Prop := ClientsFollowSize M.boot M.load M.step M.peers M.screen cols rows pushes takes

@[expose, reducible]
def WritersOnly.of {V Plan : Type} [DecidableEq Plan] (M : Machine V Plan) (cols rows : V → Nat)
    (init : Nat → Nat → V) (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V)
    (quiesce : V → V) (decodable : V → Prop) : Prop :=
  WritersOnly M.boot M.load M.step M.client? M.peers M.screen
    (fun s => (cols (M.screen s), rows (M.screen s))) M.wake
    (Terminal.Vt.Live init feed resize quiesce decodable)

@[expose, reducible]
def EndingProtocol.of {V Plan : Type} (M : Machine V Plan) : Prop :=
  EndingProtocol M.boot M.load M.step M.peers M.screen

@[expose, reducible]
def StopsExactly.of {V Plan : Type} (M : Machine V Plan) (P : Process) (o : Origin V)
    (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg) (gone : UInt32 → Nat → Nat → Bool)
    (member reaches : Nat → Nat → Bool) : Prop :=
  StopsExactly M.boot M.load M.step M.client? M.screen P.stop P.programEnd o pre ev id m gone member
    reaches

@[expose, reducible]
def EndedAnswers.of {V Plan : Type} [DecidableEq Plan] (M : Machine V Plan) : Prop :=
  EndedAnswers M.boot M.load M.step M.client?

end Linger.Session
