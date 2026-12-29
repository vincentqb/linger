module

public import Linger.Session.CoreSpec

public section

namespace Linger.Session.Wire

namespace Codec

@[expose]
def silent (W : Codec) : Codec := { W with encode := fun _ => [] }

@[expose]
def anyLevel (W : Codec) : Codec := { W with admits := fun _ => true }

@[expose]
def broken (W : Codec) : Codec := { W with failed := fun _ => true }

@[expose]
def swapSix (b : UInt8) : UInt8 := if b = 6 then 250 else if b = 250 then 6 else b

@[expose]
def renumbersInfo (W : Codec) : Codec :=
  { W with
    encode := fun m => (W.encode m).map swapSix
    feed := fun d chunk => W.feed d (chunk.map swapSix) }

@[expose]
def hoarding (W : Codec) : Codec :=
  { W with
    D := W.D × List UInt8, start := (W.start, []), failed := fun d => W.failed d.1,
    feed := fun d chunk =>
      (((W.feed d.1 chunk).1, if held (d.2 ++ chunk) = [] then [] else d.2 ++ chunk),
        (W.feed d.1 chunk).2) }

end Codec

end Linger.Session.Wire

namespace Linger.Session

open Linger.Session.Wire (Msg)

@[expose]
def Seen.windowed {S : Type} (fields : S → List (String × String)) (seen : S → Seen) (s : S) :
    Seen :=
  { seen s with
    running :=
      (seen s).running || ((fields s).lookup "idle").any fun age => age.toNat?.any (· < 3) }

@[expose]
def Seen.errorWorks {S : Type} (seen : S → Seen) (s : S) : Seen :=
  { seen s with
    progress := if (seen s).progress = some .error then some .normal else (seen s).progress }

@[expose]
def Seen.pauseWorks {S : Type} (seen : S → Seen) (s : S) : Seen :=
  { seen s with
    progress := if (seen s).progress = some .paused then some .normal else (seen s).progress }

@[expose]
def Seen.restWorks {S : Type} (owned : S → Owned) (seen : S → Seen) (s : S) : Seen :=
  { seen s with running := (owned s).commands.running.isSome }

@[expose]
def Seen.anyOutput {S : Type} (fields : S → List (String × String)) (seen : S → Seen) (s : S) :
    Seen :=
  { seen s with unseen := ((fields s).lookup "behind").any fun count => count.toNat?.any (0 < ·) }

@[expose]
def Seen.neverAsks {S : Type} (seen : S → Seen) (s : S) : Seen := { seen s with asks := false }

@[expose]
def Effect.isFinalScreen {Plan : Type} : Effect Plan → Bool
  | .finalScreen => true
  | _ => false

@[expose]
def Effect.closes {Plan : Type} : Effect Plan → Bool
  | .close _ => true
  | _ => false

@[expose]
def Effect.refuses {Plan : Type} : Effect Plan → Bool
  | .send _ (.err _) => true
  | _ => false

@[expose]
def rewritten {S F : Type} (rewrite : S → S) (step : S → Event → S × List F) (s : S) :
    Event → S × List F
  | .msg id m => (rewrite (step s (.msg id m)).1, (step s (.msg id m)).2)
  | ev => step s ev

@[expose]
def clearProgress : List UInt8 := [0x1B, 0x5D, 0x39, 0x3B, 0x34, 0x3B, 0x30, 0x07]

@[expose]
def forgetsProgress {S P : Type} (step : S → Event → S × List (Effect P)) (s : S) :
    Event → S × List (Effect P)
  | .ptyOut chunk => step s (.ptyOut (clearProgress ++ chunk))
  | ev => step s ev

@[expose]
def busyProgress : List UInt8 := [0x1B, 0x5D, 0x39, 0x3B, 0x34, 0x3B, 0x33, 0x07]

@[expose]
def outlivesCommand {S P : Type} (seen : S → Seen) (step : S → Event → S × List (Effect P))
    (s : S) : Event → S × List (Effect P)
  | .ptyOut chunk =>
    step s (.ptyOut (chunk ++ if (seen s).progress = some .indeterminate then busyProgress else []))
  | ev => step s ev

@[expose]
def without {S E Plan : Type} (drop : Effect Plan → Bool) (step : S → E → S × List (Effect Plan))
    (s : S) (ev : E) : S × List (Effect Plan) := ((step s ev).1, (step s ev).2.filter (!drop ·))

@[expose]
def recordsAlways {S E Plan : Type} (step : S → E → S × List (Effect Plan)) (s : S) (ev : E) :
    S × List (Effect Plan) := ((step s ev).1, .record (.ended .unknown) :: (step s ev).2)

@[expose]
def tellsAlways {S E Plan : Type} (step : S → E → S × List (Effect Plan)) (s : S) (ev : E) :
    S × List (Effect Plan) := ((step s ev).1, (step s ev).2 ++ [.send 0 (.ended (.exited 0))])

@[expose]
def closesFirst {S E Plan : Type} (step : S → E → S × List (Effect Plan)) (s : S) (ev : E) :
    S × List (Effect Plan) :=
  ((step s ev).1, (step s ev).2.filter Effect.closes ++ (step s ev).2.filter (!Effect.closes ·))

@[expose]
def repliesLate {S E Plan : Type} (step : S → E → S × List (Effect Plan)) (s : S) (ev : E) :
    S × List (Effect Plan) :=
  ((step s ev).1, (step s ev).2.filter (!Effect.rendered ·) ++ (step s ev).2.filter Effect.rendered)

@[expose]
def killExits {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id m =>
    ((step s (.msg id m)).1, (step s (.msg id m)).2.map fun e => if e.stops then .exit else e)
  | ev => step s ev

@[expose]
def stopsOnClose {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .closed id => ((step s (.closed id)).1, .stopProgram :: (step s (.closed id)).2)
  | ev => step s ev

@[expose]
def stopsAtEnd {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .childExited o => ((step s (.childExited o)).1, .stopProgram :: (step s (.childExited o)).2)
  | ev => step s ev

@[expose]
def stopsOnTick {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .tick now => ((step s (.tick now)).1, .stopProgram :: (step s (.tick now)).2)
  | ev => step s ev

@[expose]
def exitsOnClose {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .closed id => ((step s (.closed id)).1, (step s (.closed id)).2 ++ [.exit])
  | ev => step s ev

@[expose]
def savesOnOutput {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .ptyOut chunk => ((step s (.ptyOut chunk)).1, (step s (.ptyOut chunk)).2 ++ [.checkpoint])
  | ev => step s ev

@[expose]
def dropsOnFailure {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .checkpointFailed =>
    ((step s .checkpointFailed).1, (step s .checkpointFailed).2 ++ [.dropCheckpoint])
  | ev => step s ev

@[expose]
def endNotice : List UInt8 := [0x5B, 0x65, 0x78, 0x69, 0x74, 0x65, 0x64, 0x5D]

@[expose]
def killNotice : List UInt8 := [0x5B, 0x6B, 0x69, 0x6C, 0x6C, 0x65, 0x64, 0x5D]

@[expose]
def closeNotice : List UInt8 := [0x5B, 0x64, 0x65, 0x74, 0x61, 0x63, 0x68, 0x65, 0x64, 0x5D]

@[expose]
def notes {S F : Type} (marks : S → Event → Bool) (notice : List UInt8)
    (step : S → Event → S × List F) (s : S) (ev : Event) : S × List F :=
  bif marks s ev then ((step (step s ev).1 (.ptyOut notice)).1, (step s ev).2) else step s ev

@[expose]
def outputNotifies {S F : Type} (step : S → Event → S × List F) (s : S) : Event → S × List F
  | .ptyOut chunk =>
    ((step (step s (.ptyOut chunk)).1 (.notified chunk)).1,
      (step s (.ptyOut chunk)).2 ++ (step (step s (.ptyOut chunk)).1 (.notified chunk)).2)
  | ev => step s ev

@[expose]
def watcherSizes {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id (.resize cols rows) =>
    ((step s (.msg id (.resize cols rows))).1,
      (step s (.msg id (.resize cols rows))).2 ++ [.resizePty cols rows])
  | ev => step s ev

@[expose]
def watchesUnsized {S : Type} (peers : S → List Peer) (s : S) : List Peer :=
  (peers s).map fun c => { c with mode := if c.cols = 0 ∨ c.rows = 0 then .readOnly else c.mode }

@[expose]
def unobserved {S F : Type} (step : S → Event → S × List F) (s : S) : Event → S × List F
  | .observed _ => (s, [])
  | ev => step s ev

@[expose]
def unnotified {S F : Type} (step : S → Event → S × List F) (s : S) : Event → S × List F
  | .notified _ => (s, [])
  | ev => step s ev

@[expose]
def peeks {S F : Type} (step : S → Event → S × List F) (s : S) : Event → S × List F
  | .msg id .screen => (s, (step s (.msg id .screen)).2)
  | ev => step s ev

@[expose]
def Event.captures : Event → Bool
  | .msg _ .screen => true
  | _ => false

@[expose]
def captureNotice : List UInt8 :=
  [0x5B, 0x63, 0x61, 0x70, 0x74, 0x75, 0x72, 0x65, 0x64, 0x5D, 0x0D, 0x0A]

@[expose]
def startingNote : List UInt8 :=
  [0x53, 0x54, 0x41, 0x54, 0x55, 0x53, 0x3D, 0x73, 0x74, 0x61, 0x72, 0x74, 0x69, 0x6E, 0x67]

@[expose]
def stopsOnMalformed {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .malformed id => ((step s (.malformed id)).1, (step s (.malformed id)).2 ++ [.stopProgram])
  | ev => step s ev

@[expose]
def resizesPtyOnly {S F : Type} (step : S → Event → S × List F) (s : S) : Event → S × List F
  | .msg id (.resize cols rows) => (s, (step s (.msg id (.resize cols rows))).2)
  | ev => step s ev

@[expose]
def typingUnsized {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id .typed => ((step s (.msg id .typed)).1, (step s (.msg id .typed)).2.filter (!·.resizes))
  | ev => step s ev

@[expose]
def unknownNotice : List UInt8 := [0x5B, 0x75, 0x6E, 0x6B, 0x6E, 0x6F, 0x77, 0x6E, 0x5D]

@[expose]
def Event.isUnknown : Event → Bool
  | .msg _ m => Unknown.is m
  | _ => false

@[expose]
def mutesScreen {S F : Type} (step : S → Event → S × List F) (s : S) : Event → S × List F
  | .ptyOut chunk => (s, (step s (.ptyOut chunk)).2)
  | ev => step s ev

@[expose]
def forwardsRaw {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id (.unknown tag bytes) =>
    ((step s (.msg id (.unknown tag bytes))).1,
      (step s (.msg id (.unknown tag bytes))).2 ++ [.writePty bytes])
  | ev => step s ev

@[expose]
def Effect.focuses {Plan : Type} : Effect Plan → Bool
  | .writePty bytes => bytes == focusIn || bytes == focusOut
  | _ => false

@[expose]
def screenBare {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id .screen => ((step s (.msg id .screen)).1, [])
  | ev => step s ev

@[expose]
def infoBare {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id .info => ((step s (.msg id .info)).1, (step s (.msg id .info)).2.filter (!·.rendered))
  | ev => step s ev

@[expose]
def infoCut {S Plan : Type} (infoText : S → List UInt8) (step : S → Event → S × List (Effect Plan))
    (s : S) : Event → S × List (Effect Plan)
  | .msg id .info =>
    if Wire.infoCap < (infoText s).length then
      ((step s (.msg id .info)).1,
        (step s (.msg id .info)).2.dropLast ++
          [.send id (.infoReply ((infoText s).take Wire.infoCap)), .send id .done])
    else step s (.msg id .info)
  | ev => step s ev

@[expose]
def infoDoneFirst {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id .info =>
    ((step s (.msg id .info)).1,
      (step s (.msg id .info)).2.takeWhile (·.infoPayload.isNone) ++
        .send id .done :: (step s (.msg id .info)).2.dropWhile (·.infoPayload.isNone))
  | ev => step s ev

@[expose]
def recordTo {Plan : Type} (to : Nat) : Effect Plan → Effect Plan
  | .send _ (.infoReply bytes) => .send to (.infoReply bytes)
  | e => e

@[expose]
def infoElsewhere {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id .info =>
    ((step s (.msg id .info)).1, (step s (.msg id .info)).2.map (recordTo (id + 1)))
  | ev => step s ev

@[expose]
def clearStatus : List UInt8 := Notify.statusKey ++ [0x3D]

@[expose]
def infoAt {S Plan : Type} (f : S → S) (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id .info => ((step s (.msg id .info)).1, (step (f s) (.msg id .info)).2)
  | ev => step s ev

@[expose]
def historyBare {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id .history => ((step s (.msg id .history)).1, [])
  | ev => step s ev

@[expose]
def detachDeaf {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id .detachAll => ((step s (.msg id .detachAll)).1, [])
  | ev => step s ev

@[expose]
def upgradeDeaf {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id (.upgrade exe) => ((step s (.msg id (.upgrade exe))).1, [])
  | ev => step s ev

@[expose]
def waitDeaf {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg _ .wait => (s, [])
  | ev => step s ev

@[expose]
def failDeaf {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .checkpointFailed => (s, [])
  | ev => step s ev

@[expose]
def Saves.deaf {Plan : Type} (v : Saves) (ev : Event) (_ : List (Effect Plan)) : Saves :=
  match ev with
  | .checkpointFailed => v
  | ev => v.hear ev

@[expose]
def Saves.sticky {Plan : Type} (v : Saves) (ev : Event) (_ : List (Effect Plan)) : Saves :=
  match ev with
  | .checkpointSaved wallS => { v with landed := some wallS }
  | ev => v.hear ev

@[expose]
def Saves.sampled {Plan : Type} (v : Saves) (ev : Event) (_ : List (Effect Plan)) : Saves :=
  match ev with
  | .observed observation => { v with landed := some observation.wallS }
  | ev => v.hear ev

@[expose]
def Saves.refreshed {Plan : Type} (v : Saves) (ev : Event) (_ : List (Effect Plan)) : Saves :=
  match ev with
  | .msg _ .info => { v with failed := false }
  | ev => v.hear ev

@[expose]
def Saves.datesAsks {Plan : Type} (v : Saves) (ev : Event) (effects : List (Effect Plan)) : Saves :=
  if effects.any Effect.saves then
    { v with
      failed := false, landed := some (clock [ev] / 1000) }
  else v.hear ev

@[expose]
def unanswering {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .ptyOut chunk => ((step s (.ptyOut chunk)).1, (step s (.ptyOut chunk)).2.filter (·.pty?.isNone))
  | ev => step s ev

@[expose]
def writesFirst {S E Plan : Type} (step : S → E → S × List (Effect Plan)) (s : S) (ev : E) :
    S × List (Effect Plan) :=
  ((step s ev).1, (step s ev).2.filter (·.pty?.isSome) ++ (step s ev).2.filter (·.pty?.isNone))

@[expose]
def broadcastsReplies {S Plan : Type} (peers : S → List Peer)
    (step : S → Event → S × List (Effect Plan)) (s : S) : Event → S × List (Effect Plan)
  | .msg id m =>
    ((step s (.msg id m)).1,
      (step s (.msg id m)).2.flatMap fun e =>
        match e with
        | .send _ (.output bytes) =>
          ((peers s).filter (·.attached)).map fun c => .send c.id (.output bytes)
        | e => [e])
  | ev => step s ev

@[expose]
def noticesDrops {S Plan : Type} (peers : S → List Peer) (step : S → Event → S × List (Effect Plan))
    (s : S) : Event → S × List (Effect Plan)
  | .malformed id =>
    ((step s (.malformed id)).1,
      (step s (.malformed id)).2 ++
        ((peers s).filter (·.attached)).map fun c =>
          .send c.id (.output "linger: dropped a connection\r\n".toUTF8.toList))
  | ev => step s ev

@[expose]
def evenly (bytes : List UInt8) : List (List UInt8) :=
  (List.range ((bytes.length + 65535) / 65536)).map fun i => (bytes.drop (i * 65536)).take 65536

@[expose]
def cutsEvenly {S Plan : Type} (peers : S → List Peer) (step : S → Event → S × List (Effect Plan))
    (s : S) : Event → S × List (Effect Plan)
  | .ptyOut chunk =>
    ((step s (.ptyOut chunk)).1,
      (step s (.ptyOut chunk)).2.filter (!·.isOutput) ++
        ((peers s).filter (·.attached)).flatMap fun c =>
          (evenly
                (((step s (.ptyOut chunk)).2.filter (Effect.only c.id)).filterMap
                    Effect.outputPayload).flatten).map
            fun frame => .send c.id (.output frame))
  | ev => step s ev

@[expose]
def rawSource (peers : List Peer) (c : Peer) : Nat :=
  if c.joined then ((peers.find? fun d => d.attached && !d.joined).map (·.id)).getD c.id else c.id

@[expose]
def joinersRaw {S Plan : Type} (peers : S → List Peer) (step : S → Event → S × List (Effect Plan))
    (s : S) : Event → S × List (Effect Plan)
  | .ptyOut chunk =>
    ((step s (.ptyOut chunk)).1,
      (step s (.ptyOut chunk)).2.filter (!·.isOutput) ++
        ((peers s).filter (·.attached)).flatMap fun c =>
          (((step s (.ptyOut chunk)).2.filter (Effect.only (rawSource (peers s) c))).filterMap
                Effect.outputPayload).map
            fun frame => .send c.id (.output frame))
  | ev => step s ev

@[expose]
def redrawsResizes {S V Plan : Type} (client? : S → Nat → Option Peer) (screen : S → V)
    (redraw : V → List UInt8) (step : S → Event → S × List (Effect Plan)) (s : S) (ev : Event) :
    S × List (Effect Plan) :=
  ((step s ev).1,
    (step s ev).2 ++
      (match ev with
      | .msg id (.resize ..) =>
        if (client? s id).any (·.attached) then [.send id (.output (redraw (screen (step s ev).1)))]
        else []
      | _ => []))

@[expose]
def capturesAttached {S V Plan : Type} (client? : S → Nat → Option Peer) (screen : S → V)
    (capture : V → List UInt8) (step : S → Event → S × List (Effect Plan)) (s : S) (ev : Event) :
    S × List (Effect Plan) :=
  ((step s ev).1,
    (match ev with
      | .msg id .screen =>
        if (client? s id).any (·.attached) then [.send id (.output (capture (screen s)))] else []
      | _ => []) ++
      (step s ev).2)

@[expose]
def endsOnLoad {S W Plan : Type} (step : S → Event → S × List (Effect Plan))
    (load : List UInt8 → Option (S × W)) (bytes : List UInt8) : Option (S × W) :=
  (load bytes).map fun r => ((step r.1 (.childExited .unknown)).1, r.2)

end Linger.Session

namespace Linger.Session

@[expose]
def Offloop.eager {R W : Type} (o : Offloop R W) (w : W) : Offloop R W × Option W := (o, some w)

@[expose]
def Offloop.skipsBusy {R W : Type} (o : Offloop R W) (w : W) : Offloop R W × Option W :=
  if o.running.isSome then (o, none) else (o, some w)

@[expose]
def Offloop.waitsAlways {R W : Type} (o : Offloop R W) (w : W) : Offloop R W × Option W :=
  ({ o with waiting := some w }, none)

end Linger.Session

namespace Linger.Session.Driver

@[expose]
def unheard {Plan : Type} : (eff : Effect Plan) → Reply eff → Reply eff
  | .send .., _ | .replay .., _ | .close .., _ => false
  | .writePty .., same | .resizePty .., same | .restart .., same | .stopProgram, same | .hangUp,
    same | .checkpoint, same | .dropCheckpoint, same | .finalScreen, same | .dropFinalScreen, same |
    .record _, same | .exit, same | .upgrade .., same => same

@[expose]
def deaf (D : Driver) : Driver where
  run := fun step => fun execute r events =>
    D.run step
      (fun st world eff =>
        (fun answer => (answer.1, unheard eff answer.2)) <$> execute st world eff)
      r events

@[expose]
def restless (D : Driver) : Driver where
  run := fun step => fun execute r events =>
    events.foldlM (fun r ev => D.run step execute { r with exiting := false } [ev]) r

end Linger.Session.Driver

namespace Linger.Session.Checkpoint

namespace Store

@[expose]
def refusing {V : Type} (S : Store V) : Store V := { S with load := fun _ => none }

@[expose]
def savesOnly {V : Type} (S : Store V) (c : Ckpt V) : Store V :=
  { S with save := fun _ => S.save c }

@[expose]
def forgetsDescription {V : Type} (S : Store V) : Store V :=
  { S with
    load := fun b =>
      (S.load b).map fun c => { c with fields := c.fields.filter (·.1 != "description") } }

@[expose]
def versionBlind {V : Type} (S : Store V) : Store V :=
  { S with load := fun b => S.load (b.set! 4 13) }

@[expose]
def forgetsRepeat {V : Type} (S : Store V) (feed : V → List UInt8 → V) : Store V :=
  { S with save := fun c => S.save { c with vt := feed c.vt [0x7F] } }

@[expose]
def exacting {V : Type} (S : Store V) : Store V :=
  { S with load := fun b => (S.load b).filter fun c => (S.save c).data == b.data }

@[expose]
def unbounded {V : Type} (S : Store V) : Store V := { S with within := fun _ => true }

@[expose]
def outOfBounds {V : Type} (S : Store V) : Store V := { S with within := fun _ => false }

@[expose]
def alwaysRunning {V : Type} (S : Store V) : Store V :=
  { S with writeRecord := fun _ => S.writeRecord (.running none) }

@[expose]
def fallsBack {V : Type} (S : Store V) (c : Ckpt V) : Store V :=
  { S with load := fun b => (S.load b).or (some c) }

@[expose]
def unreaped {V : Type} (S : Store V) : Store V :=
  { S with
    writeRecord := fun record =>
      match record with
      | .ended _ => S.writeRecord (.ended .unknown)
      | record => S.writeRecord record }

@[expose]
def leavesRunning {V : Type} (S : Store V) : Store V :=
  { S with
    writeRecord := fun record =>
      match record with
      | .saved _ => S.writeRecord (.running none)
      | record => S.writeRecord record }

@[expose]
def presumesSuccess {V : Type} (S : Store V) : Store V :=
  { S with
    writeRecord := fun record =>
      match record with
      | .running _ => S.writeRecord (.ended (.exited 0))
      | record => S.writeRecord record }

@[expose]
def neverPublishes {V : Type} (S : Store V) : Store V := { S with published := fun _ => none }

@[expose]
def listsInterruptedEnded {V : Type} (S : Store V) : Store V :=
  { S with
    savedRow := fun found head =>
      match found with
      | .found bytes =>
        match Record.decode bytes with
        | some (.ended outcome) => (.ended outcome.status.toNat, (S.savedRow found head).2)
        | _ => S.savedRow found head
      | _ => S.savedRow found head }

@[expose]
def listsBare {V : Type} (S : Store V) : Store V :=
  { S with savedRow := fun found head => ((S.savedRow found head).1, []) }

@[expose]
def listsFailedAsMissing {V : Type} (S : Store V) : Store V :=
  { S with
    savedRow := fun found head =>
      match found with
      | .failed _ => S.savedRow .missing head
      | _ => S.savedRow found head }

@[expose]
def listsUndated {V : Type} (S : Store V) : Store V :=
  { S with savedRow := fun found _ => S.savedRow found [] }

@[expose]
def listsEndedDated {V : Type} (S : Store V) : Store V :=
  { S with
    savedRow := fun found head =>
      match S.savedRow found head with
      | (.ended status, fields) =>
        (.ended status,
          fields ++ (S.asked (head.take askedSpan)).toList.map fun t => ("lastsave", toString t))
      | row => row }

@[expose]
def tellsRunning {V : Type} (S : Store V) : Store V := { S with told := fun _ => none }

@[expose]
def tellsKept {V : Type} (S : Store V) : Store V :=
  { S with told := fun fields => (S.told fields).map fun left => (left.1, true) }

@[expose]
def publishesWorking {V : Type} (S : Store V) : Store V :=
  { S with
    published := fun bytes =>
      (S.published bytes).map fun seen =>
        if Record.headed 3 bytes && seen.running then
          { seen with
            running := false, progress := some .indeterminate }
        else seen }

@[expose]
def padsSaved {V : Type} (S : Store V) : Store V :=
  { S with
    writeRecord := fun record =>
      match record with
      | .saved signal => S.writeRecord (.saved signal) ++ [0]
      | record => S.writeRecord record }

@[expose]
def askedBlind {V : Type} (S : Store V) : Store V := { S with asked := fun _ => none }

@[expose]
def savesUndated {V : Type} (S : Store V) : Store V :=
  { S with save := fun c => S.save { c with asked := none } }

@[expose]
def datesUnheaded {V : Type} (S : Store V) : Store V :=
  { S with asked := fun b => (S.asked b).orElse fun _ => some 0 }

end Store

end Linger.Session.Checkpoint

namespace Linger.Session

namespace Framing

@[expose]
def forgetful (P : Framing) : Framing :=
  { P with release := fun f id => (P.start, (P.release f id).2) }

@[expose]
def batched (P : Framing) : Framing :=
  { P with
    release := fun f id =>
      ((P.release (P.release f id).1 id).1,
        (P.release f id).2 ++ (P.release (P.release f id).1 id).2) }

@[expose]
def quiet (P : Framing) : Framing := { P with holds := fun _ => false }

@[expose]
def stalled (P : Framing) : Framing := { P with release := fun f _ => (f, []) }

@[expose]
def unread (P : Framing) : Framing := { P with take := fun f _ => f }

@[expose]
def greedy (P : Framing) : Framing :=
  { P with fences := fun f id reads => P.fences f id [reads.flatten] }

@[expose]
def hasty (P : Framing) : Framing :=
  { P with fences := fun f id reads => P.release (P.take f (reads.headD [])) id }

@[expose]
def deaf (P : Framing) : Framing := { P with fences := fun f _ _ => (f, []) }

@[expose]
def hoarding (P : Framing) : Framing :=
  { P with
    F := P.F × List UInt8, start := (P.start, []),
    take := fun f chunk => (P.take f.1 chunk, f.2 ++ chunk),
    release := fun f id => (((P.release f.1 id).1, f.2), (P.release f.1 id).2),
    pending := fun f id => P.pending f.1 id, holds := fun f => P.holds f.1,
    fences := fun f id reads =>
      (((P.fences f.1 id reads).1, f.2 ++ reads.headD []), (P.fences f.1 id reads).2) }

end Framing

end Linger.Session

namespace Linger.Session.Start

@[expose]
def headless (bytes : ByteArray) : Option (List (List UInt8)) :=
  (nulEnded [] [] bytes.data.toList).bind fun parts => parts.tail?

end Linger.Session.Start

namespace Linger.Session.Buf

namespace Queue

@[expose]
def keepsPrefix (Q : Queue) : Queue :=
  { Q with offer := fun cap b frame => Q.offer cap b (frame.extract 0 (cap - Q.owed b)) }

@[expose]
def refusesAll (Q : Queue) : Queue := { Q with offer := fun _ b _ => (b, true) }

@[expose]
def uncounted (Q : Queue) : Queue :=
  { Q with
    owed := fun _ => 0, offer := fun cap b frame => Q.offer (cap + Q.owed b) b frame }

@[expose]
def admitsAll (Q : Queue) : Queue := { Q with admits := fun _ _ _ => true }

end Queue

end Linger.Session.Buf

namespace Linger.Session.Outbox

variable {V Plan : Type}

@[expose]
def cutsPast (codec : Wire.Codec) (X : Outbox V Plan) : Outbox V Plan :=
  { X with
    send := fun cap o m =>
      if cap < Outbox.owed X o + (codec.encode m).length then none else X.send cap o m }

@[expose]
def dropsHeld (X : Outbox V Plan) : Outbox V Plan :=
  { X with
    mark := fun limits now o v =>
      if X.shows o && decide (limits.cap < Outbox.owed X o) then X.owing (X.pending o) (X.shows o)
      else X.mark limits now o v }

@[expose]
def resumes (codec : Wire.Codec) (X : Outbox V Plan) : Outbox V Plan :=
  { X with
    send := fun cap o m =>
      if
          X.shows o && Outbox.output m &&
            decide (cap < Outbox.owed X o + (codec.encode m).length) then
        some o
      else X.send cap o m
    mark := fun _ _ o _ => o }

@[expose]
def hoards (X : Outbox V Plan) : Outbox V Plan :=
  { X with
    mark := fun limits now o v =>
      X.mark
        { limits with
          cap := Outbox.owed X o, redraw := Outbox.owed X o }
        now o v }

@[expose]
def hasty (X : Outbox V Plan) : Outbox V Plan :=
  { X with mark := fun limits now o v => X.mark { limits with staleMs := 0 } now o v }

@[expose]
def patient (X : Outbox V Plan) : Outbox V Plan :=
  { X with mark := fun limits now o v => X.mark { limits with redraw := limits.cap } now o v }

@[expose]
def readsAll (X : Outbox V Plan) : Outbox V Plan := { X with reads := fun _ _ => true }

@[expose]
def uncounted {R : Type} (codec : Wire.Codec) (pushes takes : V → Nat) (history : V → Array R)
    (X : Outbox V Plan) : Outbox V Plan :=
  { X with
    fill := fun now at? step o =>
      (X.fill now at? step o).map fun o' =>
        match at?, (X.held o).head? with
        | some v, some (.restart (some counts)) =>
          X.advance o' (codec.encode (Outbox.missed pushes takes history counts v)).length
        | _, _ => o' }

@[expose]
def unsized (codec : Wire.Codec) (cols rows : V → Nat) (X : Outbox V Plan) : Outbox V Plan :=
  { X with
    fill := fun now at? step o =>
      (X.fill now at? step o).map fun o' =>
        match at?, (X.held o).head? with
        | some v, some (.restart none) =>
          X.advance o' (codec.encode (Outbox.sized cols rows v)).length
        | _, _ => o' }

@[expose]
def unrestarting (X : Outbox V Plan) : Outbox V Plan := { X with restart := fun o _ => o }

@[expose]
def asksWhileOwing (X : Outbox V Plan) : Outbox V Plan := { X with ready := fun _ o => X.busy o }

@[expose]
def asksOnlyCommitted (X : Outbox V Plan) : Outbox V Plan :=
  { X with ready := fun _ o => !(X.pending o).isEmpty }

@[expose]
def asksOnlyFresh (X : Outbox V Plan) : Outbox V Plan :=
  { X with ready := fun at? o => X.ready at? o && (X.pending o).isEmpty }

end Linger.Session.Outbox

namespace Linger.Session.Names

@[expose]
def renameReid (t : Table) (old new _id : String) : Table :=
  (new, new) :: t.filter (fun e => e.1 != old)

@[expose]
def claimSelf (t : Table) (name _id : String) : Table := (name, name) :: t

@[expose]
def resolveStale (t : Table) (name : String) : Option String :=
  (t.lookup name).orElse fun _ => some name

@[expose]
def nameOfBare (_t : Table) (id : String) : Option String := some id

@[expose]
def sweptBy (named' : Table → String → Bool) (t : Table) (held replaced : List String)
    (files : List File) (_ : Contents) : List File :=
  files.filter fun f =>
    (File.id f).any fun id => !held.contains id && (replaced.contains id || !named' t id)

@[expose]
def sweepWhole (N : Directory)
    (sweep' : Table → List String → List String → List File → Contents → List File) (read : Read)
    (held replaced : List String) (listing : Listing) (contents : Contents) : List File :=
  ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
        (filesOf listing).toOption.map fun files => sweep' t held replaced files contents).getD
    []

@[expose]
def pruneWhole (N : Directory) (prune' : Table → List String → List File → Table) (read : Read)
    (held : List String) (listing : Listing) : Table :=
  ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
        (filesOf listing).toOption.map fun files => t.removeAll (prune' t held files)).getD
    []

@[expose]
def listed : Listing → List File
  | [] => []
  | (dir, .found names) :: rest =>
    names.map (fun name => ({ dir := dir, name := name } : File)) ++ listed rest
  | _ :: rest => listed rest

@[expose]
def splitSecond (base : String) : String :=
  String.ofList
      (base.toList.take
        (((List.range (base.toList.length + 1)).filter fun n =>
              decide
                (((base.toList.take n).map Char.utf8Size).sum ≤ Target.Name.maxBytes - 2)).foldl
          max 0)) ++
    "-2"

@[expose]
def inUse (ids : List String) (t : Table) (name : String) : Bool :=
  (t.lookup name).isSome ||
    (decide (Target.Name.Valid name) && !t.any (·.2 == name) && ids.contains name)

@[expose]
def relinkWalk (base : Carried → String → String) (taken' : Table → String → Bool)
    (ids : List String) (carried : String → Carried) (t done : Table) : List String → Table
  | [] => done
  | id :: rest =>
    relinkWalk base taken' ids carried t
      (done ++
        [((((List.range ((t ++ done).length + ids.length + 2)).map fun i =>
                      relinkCandidate (base (carried id) id) (i + 1)).find?
                  fun c => !taken' (t ++ done) c).getD
              (base (carried id) id),
            id)])
      rest

@[expose]
def relinkBaseDigits (carried : Carried) (id : String) : String :=
  match carried with
  | .name name => name
  | _ => String.ofList (id.toList.drop 1)

@[expose]
def relinkBaseUncut (carried : Carried) (id : String) : String :=
  match carried with
  | .name name => name
  | _ => if decide (Target.Name.Valid id) then id else String.ofList (id.toList.drop 1)

@[expose]
def undecodableFailed (contents : Contents) : Contents :=
  contents.map fun c =>
    (c.1,
      match c.2 with
      | .found bytes =>
        if
            c.1.dir == "" && c.1.name.endsWith ".name" &&
              Carried.of (.found bytes) == .undecodable then
          .failed ""
        else .found bytes
      | found => found)

@[expose]
def leastOf (entries : Table) (id : String) : Option String :=
  leastName (entries.filterMap fun e => if e.2 == id then some e.1 else none)

namespace Directory

@[expose]
def locksBriefly (N : Directory) : Directory := { N with lockWaitMs := 1000 }

@[expose]
def locksForAnHour (N : Directory) : Directory := { N with lockWaitMs := 3600000 }

@[expose]
def waitsOutOwner (N : Directory) : Directory :=
  { N with onLock := fun holder expired => N.onLock (holder.map fun _ => .transient) expired }

@[expose]
def stale (N : Directory) : Directory := { N with resolve := resolveStale }

@[expose]
def reid (N : Directory) : Directory := { N with rename := renameReid }

@[expose]
def selfClaimed (N : Directory) : Directory := { N with claim := claimSelf }

@[expose]
def bare (N : Directory) : Directory := { N with nameOf := nameOfBare }

@[expose]
def alwaysMoves (N : Directory) : Directory := { N with renamePlan := fun _ _ _ _ => .move }

@[expose]
def replacing (N : Directory) : Directory := { N with call := fun _ => .replace }

@[expose]
def unguarded (N : Directory) : Directory :=
  { N with nameOf := fun t id => ((t.find? (·.2 == id)).map (·.1)).orElse fun _ => N.nameOf [] id }

@[expose]
def entriesOnly (N : Directory) : Directory :=
  { N with
    resolve := fun t name => t.lookup name
    nameOf := fun t id => (t.find? (·.2 == id)).map (·.1) }

@[expose]
def keepsOld (N : Directory) : Directory := { N with rename := fun t _ new id => (new, id) :: t }

@[expose]
def dropsId (N : Directory) : Directory :=
  { N with rename := fun t old new id => (new, id) :: t.filter (fun e => e.1 != old && e.2 != old) }

@[expose]
def reserving (N : Directory) : Directory :=
  { N with claim := fun t name id => (name, id) :: (name, "") :: t }

@[expose]
def evicting (N : Directory) : Directory :=
  { N with claim := fun t name id => (name, id) :: t.filter (fun e => e.2 != name) }

@[expose]
def unspelled (N : Directory) : Directory := { N with entryFile := fun name => name }

@[expose]
def socketOnly (N : Directory) : Directory := { N with enters := fun socket _ => socket }

@[expose]
def neverEnters (N : Directory) : Directory := { N with enters := fun _ _ => false }

@[expose]
def keepsLocks (N : Directory) : Directory := { N with release := fun records _ => records }

@[expose]
def dashless (N : Directory) : Directory :=
  { N with
    entryName := fun file => if file.toList.head? = some '-' then none else N.entryName file }

@[expose]
def prefixed (N : Directory) : Directory :=
  { N with
    entryFile := fun name => "=" ++ N.entryFile name
    entryName := fun file =>
      match file.toList with
      | '=' :: rest => N.entryName (String.ofList rest)
      | _ => none }

@[expose]
def freshOnly (N : Directory) : Directory :=
  { N with idOf := fun bytes => (N.idOf bytes).filter fun id => id.toList.head? = some '.' }

@[expose]
def newlined (N : Directory) : Directory :=
  { N with
    entryBytes := fun id => N.entryBytes id ++ [10]
    idOf := fun bytes => if bytes.getLast? = some 10 then N.idOf bytes.dropLast else none }

@[expose]
def untrimmed (N : Directory) : Directory :=
  { N with idOf := fun bytes => (N.idOf bytes).filter fun id => id.toUTF8.data.toList == bytes }

@[expose]
def sweepsNothing (N : Directory) : Directory := { N with sweep := fun _ _ _ _ _ => [] }

@[expose]
def sweepsHeld (N : Directory) : Directory :=
  { N with
    sweep := sweepWhole N fun t _ replaced files contents => swept t [] replaced files contents }

@[expose]
def sweepsKeys (N : Directory) : Directory :=
  { N with sweep := sweepWhole N (sweptBy fun t id => t.any (·.2 == id)) }

@[expose]
def keepsShadowed (N : Directory) : Directory :=
  { N with
    sweep := sweepWhole N (sweptBy fun t id => t.any (·.2 == id) || decide (Target.Name.Valid id)) }

@[expose]
def sweepsEntered (N : Directory) : Directory :=
  { N with
    sweep :=
      sweepWhole N (sweptBy fun t id => decide (Target.Name.Valid id) && !t.any (·.1 == id)) }

@[expose]
def sweepsStrays (N : Directory) : Directory :=
  { N with
    sweep :=
      sweepWhole N fun t held replaced files _ =>
        files.filter fun f =>
          (File.id f).all fun id => !held.contains id && (replaced.contains id || !named t id) }

@[expose]
def keepsLogs (N : Directory) : Directory :=
  { N with
    sweep :=
      sweepWhole N fun t held replaced files contents =>
        (swept t held replaced files contents).filter (·.dir != "logs") }

@[expose]
def keepsReplaced (N : Directory) : Directory :=
  { N with sweep := sweepWhole N fun t held _ files contents => swept t held [] files contents }

@[expose]
def prunesNothing (N : Directory) : Directory := { N with prune := fun _ _ _ => [] }

@[expose]
def prunesHeld (N : Directory) : Directory :=
  { N with prune := pruneWhole N fun t _ files => pruned t [] files }

@[expose]
def prunesRecorded (N : Directory) : Directory :=
  { N with prune := pruneWhole N fun t held _ => pruned t held [] }

@[expose]
def keepsOnFiles (N : Directory) : Directory :=
  { N with
    prune :=
      pruneWhole N fun t held files =>
        t.filter fun e =>
          there held files e.2 ||
            [(⟨"", e.2 ++ ".lock"⟩ : File), ⟨".locks", e.2 ++ ".lock"⟩,
                  ⟨".locks", e.2 ++ ".daemon"⟩, ⟨"logs", e.2 ++ ".log"⟩].any
              files.contains }

@[expose]
def prunesByName (N : Directory) : Directory :=
  { N with prune := pruneWhole N fun t held files => t.filter fun e => there held files e.1 }

@[expose]
def sweepsUnread (N : Directory) : Directory :=
  { N with
    sweep := fun read held replaced listing contents =>
      ((filesOf listing).toOption.map fun files =>
            swept (readable N read) held replaced files contents).getD
        [] }

@[expose]
def sweepsUnlisted (N : Directory) : Directory :=
  { N with
    sweep := fun read held replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.map fun t =>
            swept t held replaced (listed listing) contents).getD
        [] }

@[expose]
def prunesUnread (N : Directory) : Directory :=
  { N with
    prune := fun read held listing =>
      ((filesOf listing).toOption.map fun files =>
            (readable N read).filter fun e => !there held files e.2).getD
        [] }

@[expose]
def prunesUnlisted (N : Directory) : Directory :=
  { N with
    prune := fun read held listing =>
      ((wholeOf N.entryName N.idOf read).toOption.map fun t =>
            t.filter fun e => !there held (listed listing) e.2).getD
        [] }

@[expose]
def linksUnflushed (N : Directory) : Directory :=
  { N with flushes := { N.flushes with bytes := false } }

@[expose]
def dirUnflushed (N : Directory) : Directory :=
  { N with flushes := { N.flushes with directory := false } }

@[expose]
def sweepsOrphans (N : Directory) : Directory := { N with sweep := sweepWhole N (sweptBy named) }

@[expose]
def tellsNoOrphans (N : Directory) : Directory := { N with orphans := fun _ _ _ _ => [] }

@[expose]
def unreadAsAbsent (N : Directory) : Directory :=
  { N with lookup := fun read _ name => .leads (N.resolve (readable N read) name) }

@[expose]
def unlistedAsMissing (N : Directory) : Directory :=
  { N with
    lookup := fun read record name =>
      match read with
      | .failed _ => N.lookup .missing record name
      | read => N.lookup read record name }

@[expose]
def tellsNoUnread (N : Directory) : Directory := { N with unread := fun _ => [] }

@[expose]
def relinksNothing (N : Directory) : Directory := { N with relinks := fun _ _ _ _ => [] }

@[expose]
def relinksTaken (N : Directory) : Directory :=
  { N with
    relinks := fun read replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files =>
              (relinkable t replaced files contents).map fun id =>
                (relinkCandidate (relinkBase (carriedIn files contents id) id) 1, id)).getD
        [] }

@[expose]
def relinksUnkept (N : Directory) : Directory :=
  { N with
    relinks := fun read replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files =>
              relinkFrom (idsIn files) (carriedIn files contents) t []
                (relinkOrder files contents
                  ((idsIn files).filter fun id =>
                    orphan t (carriedIn files contents) replaced id &&
                      !(carriedIn files contents id).unreadable &&
                      !dismissedOnly files contents id))).getD
        [] }

@[expose]
def keepsDismissed (N : Directory) : Directory :=
  { N with
    sweep :=
      sweepWhole N fun t held replaced files contents =>
        files.filter fun f =>
          (File.id f).any fun id =>
            !held.contains id &&
              (replaced.contains id || !linked t (carriedIn files contents) id) &&
              !(orphan t (carriedIn files contents) replaced id &&
                  ((carriedIn files contents id).unreadable || there [] files id)) }

@[expose]
def dropsEnded (N : Directory) : Directory :=
  { N with
    sweep :=
      sweepWhole N fun t held replaced files contents =>
        files.filter fun f =>
          (File.id f).any fun id =>
            !held.contains id &&
              (replaced.contains id || !linked t (carriedIn files contents) id) &&
              !(orphan t (carriedIn files contents) replaced id &&
                  ((carriedIn files contents id).unreadable ||
                    files.contains ⟨"", id ++ ".ckpt"⟩)) }

@[expose]
def writesNoRecords (N : Directory) : Directory := { N with records := fun _ _ _ _ => [] }

@[expose]
def shadowsCarried (N : Directory) : Directory :=
  { N with
    sweep :=
      sweepWhole N fun t held replaced files contents =>
        files.filter fun f =>
          (File.id f).any fun id =>
            !held.contains id && (replaced.contains id || !named t id) &&
              !(orphan t (fun _ => .absent) replaced id && keptWhole files contents id) }

@[expose]
def sweepsUnreadRecords (N : Directory) : Directory :=
  { N with
    sweep :=
      sweepWhole N fun t held replaced files contents =>
        swept t held replaced files
          (contents.map fun c =>
            (c.1,
              match c.2 with
              | .failed _ => .missing
              | found => found)) }

@[expose]
def keysUnchecked (N : Directory) : Directory :=
  { N with lookup := fun read _ name => N.lookup read .missing name }

@[expose]
def recordUnreadAsAbsent (N : Directory) : Directory :=
  { N with
    lookup := fun read record name =>
      N.lookup read
        (match record with
        | .failed _ => .missing
        | found => found)
        name }

@[expose]
def showsUnchecked (N : Directory) : Directory := { N with shows := fun t _ id => N.nameOf t id }

@[expose]
def recordsHeadless (N : Directory) : Directory :=
  { N with recordBytes := fun name => name.toUTF8.data.toList }

@[expose]
def sweepsTakenKeys (N : Directory) : Directory :=
  { N with
    sweep :=
      sweepWhole N fun t held replaced files contents =>
        files.filter fun f =>
          (File.id f).any fun id =>
            !held.contains id &&
              (replaced.contains id || !linked t (carriedIn files contents) id) &&
              !(!replaced.contains id &&
                  !(decide (Target.Name.Valid id) && keeps (carriedIn files contents id) id) &&
                  !t.any (·.2 == id) &&
                  keptWhole files contents id) }

@[expose]
def relinksDigits (N : Directory) : Directory :=
  { N with
    relinks := fun read replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files =>
              relinkWalk relinkBaseDigits (taken (idsIn files) (carriedIn files contents))
                (idsIn files) (carriedIn files contents) t []
                (relinkable t replaced files contents)).getD
        [] }

@[expose]
def relinksAroundRenamed (N : Directory) : Directory :=
  { N with
    relinks := fun read replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files =>
              relinkWalk relinkBase (inUse (idsIn files)) (idsIn files) (carriedIn files contents) t
                [] (relinkable t replaced files contents)).getD
        [] }

@[expose]
def strandsUndecodable (N : Directory) : Directory :=
  { N with
    relinks := fun read replaced listing contents =>
      N.relinks read replaced listing (undecodableFailed contents) }

@[expose]
def relinksNewer (N : Directory) : Directory :=
  { N with
    relinks := fun read replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files =>
              relinkFrom (idsIn files) (carriedIn files contents) t []
                (relinkOrder files contents
                  ((idsIn files).filter fun id =>
                    orphan t (carriedIn files contents) replaced id &&
                      keptWhole files contents id))).getD
        [] }

@[expose]
def recordsOverNewer (N : Directory) : Directory :=
  { N with
    records := fun read replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files =>
              (sortIds (idsIn files)).filterMap fun id =>
                (leastOf (t ++ relinked t replaced files contents) id).bind fun name =>
                  if carriedIn files contents id != .name name then some (id, name) else none).getD
        [] }

@[expose]
def writesUnlocked (N : Directory) : Directory :=
  { N with writes := fun first _ => writesOf N first }

@[expose]
def writesPastDeadline (N : Directory) : Directory :=
  { N with nextWrite := fun _ _ left => left.head?.map fun w => (w, left.tail) }

@[expose]
def recordsUnreplaced (N : Directory) : Directory := { N with recordCall := .renameNew }

@[expose]
def newerAsDamaged (N : Directory) : Directory :=
  { N with
    lookup := fun read record name =>
      match N.lookup read record name with
      | .unread (.recordNewer id _) => .unread (.recordUndecodable id)
      | found => found }

@[expose]
def writesToLockWait (N : Directory) : Directory :=
  { N with nextWrite := writeWithin Names.lockWaitMs }

@[expose]
def tellsFirstLook (N : Directory) : Directory :=
  { N with
    told := fun first held outcomes =>
      { N.told first held outcomes with
        relinked := N.relinks first.read [] first.listing first.contents } }

@[expose]
def tellsNoFailures (N : Directory) : Directory :=
  { N with told := fun first held outcomes => { N.told first held outcomes with failed := [] } }

@[expose]
def tellsNoneLeft (N : Directory) : Directory :=
  { N with told := fun first held outcomes => { N.told first held outcomes with left := [] } }

@[expose]
def tellsYielded (N : Directory) : Directory :=
  { N with
    told := fun first held outcomes =>
      N.told first held (outcomes.map fun o => if o == .yielded then .failed "" else o) }

@[expose]
def relinksInListingOrder (N : Directory) : Directory :=
  { N with
    relinks := fun read replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files =>
              relinkFrom (idsIn files) (carriedIn files contents) t []
                ((idsIn files).filter fun id =>
                  orphan t (carriedIn files contents) replaced id &&
                    !(carriedIn files contents id).unreadable &&
                    keptWhole files contents id)).getD
        [] }

@[expose]
def relinksUncut (N : Directory) : Directory :=
  { N with
    relinks := fun read replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files =>
              relinkWalk relinkBaseUncut (taken (idsIn files) (carriedIn files contents))
                (idsIn files) (carriedIn files contents) t []
                (relinkable t replaced files contents)).getD
        [] }

@[expose]
def relinksSplit (N : Directory) : Directory :=
  { N with
    relinks := fun read replaced listing contents =>
      ((filesOf listing).toOption.map fun files =>
            (N.relinks read replaced listing contents).map fun e =>
              let base := relinkBase (carriedIn files contents e.2) e.2
              (if e.1 = relinkCandidate base 2 then splitSecond base else e.1, e.2)).getD
        [] }

@[expose]
def recordsEachEntry (N : Directory) : Directory :=
  { N with
    records := fun read replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files =>
              (t ++ relinked t replaced files contents).filterMap fun e =>
                if
                    (idsIn files).contains e.2 && carriedIn files contents e.2 != .name e.1 &&
                      !(carriedIn files contents e.2).unreadable then
                  some (e.2, e.1)
                else none).getD
        [] }

@[expose]
def relinksUnread (N : Directory) : Directory :=
  { N with
    relinks := fun read replaced listing contents =>
      N.relinks
        (match read with
        | .failed _ => .found []
        | read => read)
        replaced listing contents }

@[expose]
def replacesUnforgotten (N : Directory) : Directory :=
  { N with replaces := [.unname, .place, .sweep] }

@[expose]
def replacesUnmoved (N : Directory) : Directory := { N with replaces := [.forget, .sweep] }

end Directory

end Linger.Session.Names

namespace Linger.Session

@[expose]
def listensTcp (listens : String → String → List Os.Listen.Endpoint) (dir id : String) :
    List Os.Listen.Endpoint := listens dir id ++ [.tcp 8080]

namespace Process

@[expose]
def claimsBriefly (P : Process) : Process := { P with claimWaitMs := 1000 }

@[expose]
def probesBriefly (P : Process) : Process := { P with probeMs := 1000 }

@[expose]
def repliesBriefly (P : Process) : Process := { P with replyMs := 2000 }

@[expose]
def drainsBriefly (P : Process) : Process := { P with drainTimeoutMs := 3000 }

@[expose]
def claimsForAnHour (P : Process) : Process := { P with claimWaitMs := 3600000 }

@[expose]
def probesForAnHour (P : Process) : Process := { P with probeMs := 3600000 }

@[expose]
def repliesForAnHour (P : Process) : Process := { P with replyMs := 3600000 }

@[expose]
def knocksInAnHour (P : Process) : Process := { P with knocks := fun _ => 3600000 }

@[expose]
def knocksOnce (P : Process) : Process :=
  { P with knocks := fun knocked => if knocked = 0 then P.knocks 0 else 3600000 }

@[expose]
def knocksEachSecond (P : Process) : Process := { P with knocks := fun _ => 1000 }

@[expose]
def handedForAnHour (P : Process) : Process := { P with handedWaitMs := 3600000 }

@[expose]
def drainsForAnHour (P : Process) : Process := { P with drainTimeoutMs := 3600000 }

@[expose]
def losesAnswers (P : Process) : Process :=
  { P with again := fun look => P.again look && look != .lost }

@[expose]
def givesUpOnSilence (P : Process) : Process :=
  { P with again := fun look => P.again look && look != .silent }

@[expose]
def givesUpOnQueues (P : Process) : Process :=
  { P with again := fun look => P.again look && look != .busy }

@[expose]
def asksForever (P : Process) : Process := { P with again := fun _ => true }

@[expose]
def admitsAll (P : Process) : Process := { P with admits := fun _ => maxClients }

@[expose]
def letsNone (P : Process) : Process := { P with lets := fun _ => [] }

@[expose]
def letsAny (P : Process) : Process :=
  { P with lets := fun peers => (peers.drop (maxClients / 2)).map (·.id) }

@[expose]
def listensTcp (P : Process) : Process := { P with listens := Session.listensTcp P.listens }

@[expose]
def listensNothing (P : Process) : Process := { P with listens := fun _ _ => [] }

@[expose]
def ignoresSaved (P : Process) : Process :=
  { P with result := fun heard _ fails => P.result heard false fails }

@[expose]
def takesEnding (P : Process) : Process :=
  { P with
    result := fun heard saved fails =>
      P.result (if heard = .ended then .nobody else heard) saved fails }

@[expose]
def endingRuns (P : Process) : Process :=
  { P with
    result := fun heard saved fails =>
      P.result (if heard = .ended then .live else heard) saved fails }

@[expose]
def lostIsLive (P : Process) : Process :=
  { P with heard := fun look => some ((P.heard look).getD .live) }

@[expose]
def busyAbsent (P : Process) : Process :=
  { P with unreached := fun failure => if failure = .busy then .absent else P.unreached failure }

@[expose]
def busyNobody (P : Process) : Process :=
  { P with heard := fun look => if look = .busy then some .nobody else P.heard look }

@[expose]
def unrefreshed (P : Process) : Process := { P with refreshMs := 3 * 24 * 60 * 60 * 1000 }

@[expose]
def neverRefreshes (P : Process) : Process := { P with refreshDue := fun _ _ => false }

@[expose]
def sleepsPastRefresh (P : Process) : Process := { P with pollTimeout := fun _ _ => -1 }

@[expose]
def refreshesLocksOnly (P : Process) : Process :=
  { P with
    refreshed := fun sockets state id =>
      [sockets ++ "/" ++ id ++ ".lock", state ++ "/.locks/" ++ id ++ ".lock",
        state ++ "/.locks/" ++ id ++ ".daemon"] }

@[expose]
def resumesEnding (P : Process) : Process :=
  { P with
    resumes := fun heard saved => P.resumes (if heard = .ended then .nobody else heard) saved }

@[expose]
def resumesLive (P : Process) : Process :=
  { P with
    resumes := fun heard saved => P.resumes (if heard = .live then .nobody else heard) saved }

@[expose]
def resumesFresh (P : Process) : Process :=
  { P with resumes := fun heard saved => P.resumes heard (saved || heard = .nobody) }

@[expose]
def alwaysRuns (P : Process) : Process := { P with runs := fun _ => true }

@[expose]
def neverRuns (P : Process) : Process := { P with runs := fun _ => false }

@[expose]
def awaitsSave (P : Process) : Process := { P with begins := fun saved => saved }

@[expose]
def neverBegins (P : Process) : Process := { P with begins := fun _ => false }

@[expose]
def prunesUntold (P : Process) : Process := { P with keeps := fun _ => false }

@[expose]
def unreadAsUnsaved (P : Process) : Process :=
  { P with saved := fun found => some (decide (found = .found ())) }

@[expose]
def firstReplaces (P : Process) : Process := { P with firstSave := .replace }

@[expose]
def keepsTold (P : Process) : Process := { P with keeps := fun _ => true }

@[expose]
def claimsStarted (P : Process) : Process := { P with answer := fun _ _ => .started }

@[expose]
def deniesUntold (P : Process) : Process :=
  { P with answer := fun took said => if said.isNone then .notStarted else P.answer took said }

@[expose]
def neverTells (P : Process) : Process := { P with answer := fun _ _ => .unknown }

@[expose]
def keepsLingers (P : Process) : Process :=
  { P with
    programEnv := fun id notify command =>
      command.filter (fun entry => "LINGER_".toUTF8.data.toList.isPrefixOf (Start.nameOf entry)) ++
        P.programEnv id notify command }

@[expose]
def keepsTerm (P : Process) : Process :=
  { P with
    programEnv := fun id notify command =>
      command.filter (fun entry => Start.nameOf entry == "TERM".toUTF8.data.toList) ++
        P.programEnv id notify command }

@[expose]
def dropsMalformed (P : Process) : Process :=
  { P with
    programEnv := fun id notify command =>
      P.programEnv id notify (command.filter fun entry => entry.contains 61) }

@[expose]
def dropsUnreadable (P : Process) : Process :=
  { P with
    programEnv := fun id notify command =>
      P.programEnv id notify
        (command.filter fun entry => (String.fromUTF8? entry.toByteArray).isSome) }

@[expose]
def readsUnreadableAsUnset (P : Process) : Process :=
  { P with
    varOf := fun entries name =>
      match P.varOf entries name with
      | .unreadable => .unset
      | read => read }

@[expose]
def inheritsIgnored (P : Process) : Process :=
  { P with
    reset := { dispositions := false, mask := true, descriptors := true, hugePages := true } }

@[expose]
def keepsHugePagesOff (P : Process) : Process :=
  { P with reset := { Start.cleanReset with hugePages := false } }

@[expose]
def dirOnly (P : Process) : Process :=
  { P with metadata := fun _ _ _ _ dir _ => [("start_dir", dir)] }

@[expose]
def throughShell (P : Process) : Process :=
  { P with
    programOf := fun shell argv =>
      if argv.isEmpty then (shell, #[]) else (shell, #["-c", " ".intercalate argv]) }

@[expose]
def cliOnly (P : Process) : Process := { P with started := fun _ => [("started_by", "cli")] }

@[expose]
def forcesFirst (P : Process) : Process := { P with stop := fun _ => .force }

@[expose]
def neverForces (P : Process) : Process := { P with stop := fun _ => .hangUp }

@[expose]
def forgetsKill (P : Process) : Process :=
  { P with programEnd := fun _ outcome => .childExited outcome }

@[expose]
def killedAlways (P : Process) : Process :=
  { P with programEnd := fun _ outcome => .stopped outcome }

@[expose]
def polling (P : Process) : Process := { P with pollTimeout := fun _ _ => 100 }

@[expose]
def eager (P : Process) : Process := { P with ask := Offloop.eager }

@[expose]
def skipsBusy (P : Process) : Process := { P with ask := Offloop.skipsBusy }

@[expose]
def waitsAlways (P : Process) : Process := { P with ask := Offloop.waitsAlways }

@[expose]
def dropsConns (P : Process) : Process := { P with kept := fun w => [w.listenFd, w.ptyFd] }

@[expose]
def unprobed (P : Process) : Process := { P with proceeds := fun _ => true }

@[expose]
def anyFormat (P : Process) : Process := { P with proceeds := (·.isSome) }

@[expose]
def alike (P : Process) : Process := { P with failureStatus := fun _ => 1 }

@[expose]
def failsLate (P : Process) : Process := { P with unsaved := .timedOut }

@[expose]
def deaf (P : Process) : Process := { P with stopOf := fun _ => none }

@[expose]
def nohup (P : Process) : Process :=
  { P with stopOf := fun bytes => P.stopOf (bytes.filter (· != 1)) }

@[expose]
def childStops (P : Process) : Process :=
  { P with stopOf := fun bytes => P.stopOf (bytes.map fun b => if b = 0 then 15 else b) }

@[expose]
def asksOnSignal (P : Process) : Process := { P with asks := fun t => !t.piped || t.carried }

@[expose]
def asksOnClose (P : Process) : Process := { P with asks := fun t => t.closed }

@[expose]
def asksUnpiped (P : Process) : Process := { P with asks := fun t => t.carried || t.closed }

@[expose]
def programFirst (P : Process) : Process :=
  { P with stopOf := fun bytes => (P.stopOf bytes).map fun stop => (stop.1, false) }

@[expose]
def signalFirst (P : Process) : Process :=
  { P with stopOf := fun bytes => (P.stopOf bytes).map fun stop => (stop.1, true) }

@[expose]
def lastStop (P : Process) : Process :=
  { P with
    stopOf := fun bytes =>
      (P.stopOf bytes).map fun stop =>
        ((bytes.filter stopSignals.contains).getLast?.getD stop.1, stop.2) }

@[expose]
def stopLeads (P : Process) : Process :=
  { P with endOfRound := fun stop ended => P.endOfRound (stop.map fun s => (s.1, true)) ended }

@[expose]
def stopTrails (P : Process) : Process :=
  { P with endOfRound := fun stop ended => P.endOfRound (stop.map fun s => (s.1, false)) ended }

@[expose]
def dropsStop (P : Process) : Process :=
  { P with endOfRound := fun stop ended => ((P.endOfRound stop ended).1, ended) }

@[expose]
def alwaysFences (P : Process) : Process :=
  { P with endOfRound := fun stop ended => (true, (P.endOfRound stop ended).2) }

@[expose]
def endFencesOnly (P : Process) : Process :=
  { P with endOfRound := fun stop ended => (!ended.isEmpty, (P.endOfRound stop ended).2) }

@[expose]
def tellsNothing (P : Process) : Process := { P with endOfRound := fun _ _ => (false, []) }

@[expose]
def handsNothing (P : Process) : Process := { P with handEnvironment := fun _ => ByteArray.empty }

@[expose]
def refusesHanded (P : Process) : Process := { P with takeEnvironment := fun _ => none }

@[expose]
def emptiesHanded (P : Process) : Process := { P with takeEnvironment := fun _ => some [] }

@[expose]
def headless (P : Process) : Process := { P with takeEnvironment := Start.headless }

@[expose]
def readsNoHanded (P : Process) : Process := { P with handedCap := 0 }

@[expose]
def capsAtArgs (P : Process) : Process := { P with handedCap := Os.Exec.argCap }

@[expose]
def waitsOnHanded (P : Process) : Process :=
  { P with
    handedStep := fun held seen =>
      (seen.map fun chunk => P.handedStep held (some chunk)).getD (.holds held) }

@[expose]
def takesAllHanded (P : Process) : Process :=
  { P with
    handedStep := fun held seen =>
      (seen.map fun chunk =>
            if chunk.size = 0 then Start.Handed.ends held else .holds (held ++ chunk)).getD
        .refuses }

@[expose]
def briefHanded (P : Process) : Process := { P with handedWaitMs := 0 }

@[expose]
def namesNoFormat (P : Process) : Process := { P with formatsText := "" }

@[expose]
def readsNoFormat (P : Process) : Process := { P with readFormats := fun _ => none }

@[expose]
def holdsNoAnswer (P : Process) : Process := { P with answerCap := 0 }

@[expose]
def readsNoAnswer (P : Process) : Process := { P with room := fun _ => 0 }

@[expose]
def dropsAnswer (P : Process) : Process := { P with gather := fun held _ => some held }

@[expose]
def gathersAll (P : Process) : Process :=
  { P with gather := fun held chunk => some (held ++ chunk) }

@[expose]
def lateAfterAnHour (P : Process) : Process := { P with lateMs := 3600000 }

@[expose]
def goesAhead (P : Process) : Process :=
  { P with fenceDecides := fun f w => some ((P.fenceDecides f w).getD true) }

@[expose]
def refusesSlow (P : Process) : Process :=
  { P with fenceDecides := fun f w => some ((P.fenceDecides f w).getD false) }

@[expose]
def ignoresFailures (P : Process) : Process :=
  { P with
    fenceDecides := fun f w => P.fenceDecides f fun k => if w k = .failed then .landed else w k }

@[expose]
def holdsForGood (P : Process) : Process :=
  { P with
    fenceDecides := fun f w =>
      if f = .release ∧ Disk.anyFailed f w = true then none else P.fenceDecides f w }

@[expose]
def releasesBeforeFinal (P : Process) : Process :=
  { P with
    fenceDecides := fun f w =>
      P.fenceDecides f fun k => if f = .release ∧ k = .final then .landed else w k }

@[expose]
def releasesAfterLog (P : Process) : Process :=
  { P with
    fenceDecides := fun f w =>
      if f = .release ∧ w .log = .running then none else P.fenceDecides f w }

@[expose]
def exitsUndrained (P : Process) : Process :=
  { P with fenceDecides := fun f w => if f = .exit then some true else P.fenceDecides f w }

@[expose]
def exitsOverSaves (P : Process) : Process :=
  { P with
    fenceDecides := fun f w =>
      P.fenceDecides f fun k => if f = .exit ∧ k ≠ .log then .landed else w k }

@[expose]
def keepsRefused (P : Process) : Process := { P with putsBack := fun _ _ _ => false }

@[expose]
def undoesAlways (P : Process) : Process := { P with putsBack := fun f _ k => P.putsBack f false k }

@[expose]
def flushesToBegin (P : Process) : Process :=
  { P with
    fenceFlushes := fun f k => if f = .begin ∧ k = .record then true else P.fenceFlushes f k }

@[expose]
def releasesUnflushed (P : Process) : Process :=
  { P with
    fenceFlushes := fun f k => if f = .release ∧ k = .final then false else P.fenceFlushes f k }

@[expose]
def spinsOnFailure (P : Process) : Process := { P with failedNapMs := 0 }

@[expose]
def napsForAnHour (P : Process) : Process := { P with failedNapCapMs := 3600000 }

@[expose]
def givesUpOnFailure (P : Process) : Process := { P with failedForMs := some 30000 }

@[expose]
def floodsLog (P : Process) : Process := { P with failedLogMs := 0 }

@[expose]
def callsOnLoop (c : Loop.Call) (P : Process) : Process :=
  { P with callOn := fun c' => if c' = c then none else P.callOn c' }

@[expose]
def savesOnLoop (P : Process) : Process := callsOnLoop (.write .checkpoint) P

@[expose]
def recordsOnLoop (P : Process) : Process := callsOnLoop (.write .record) P

@[expose]
def finalsOnLoop (P : Process) : Process := callsOnLoop (.write .final) P

@[expose]
def logsOnLoop (P : Process) : Process := callsOnLoop (.write .log) P

@[expose]
def refreshesOnLoop (P : Process) : Process := callsOnLoop .refresh P

@[expose]
def namesOnLoop (P : Process) : Process := callsOnLoop .name P

@[expose]
def looksOnLoop (P : Process) : Process := callsOnLoop .look P

@[expose]
def probesOnLoop (P : Process) : Process := callsOnLoop .probe P

@[expose]
def startsNoWriters (P : Process) : Process := { P with writers := [] }

@[expose]
def looksBehindSaves (P : Process) : Process :=
  { P with callOn := fun c => if c = .look then P.callOn (.write .checkpoint) else P.callOn c }

@[expose]
def looksBehindLog (P : Process) : Process :=
  { P with callOn := fun c => if c = .look then P.callOn (.write .log) else P.callOn c }

@[expose]
def waitsOnLog (P : Process) : Process :=
  { P with awaits := fun c => if c = .write .log then .upTo Loop.lookMs else P.awaits c }

@[expose]
def waitsOnDisk (P : Process) : Process :=
  { P with awaits := fun c => if c = .write .checkpoint then .upTo 5000 else P.awaits c }

@[expose]
def waitsOnProbe (P : Process) : Process :=
  { P with awaits := fun c => if c = .probe then .upTo P.probeMs else P.awaits c }

@[expose]
def looksLong (P : Process) : Process :=
  { P with awaits := fun c => if c = .look then .upTo Os.hangMs else P.awaits c }

@[expose]
def restartsAtOnce (P : Process) : Process := { P with restartAfter := fun _ => 0 }

@[expose]
def restartsUncapped (P : Process) : Process :=
  { P with restartAfter := fun before => before.elim Failures.napMs (2 * ·) }

@[expose]
def hoardsLines (P : Process) : Process :=
  { P with offer := fun _ q l => { queue := q.queue ++ [(q.dropped, l)], dropped := 0 } }

@[expose]
def dropsSilently (P : Process) : Process :=
  { P with
    offer := fun size q l => if q.bytes size + size l ≤ P.logCap then P.offer size q l else q }

@[expose]
def miscountsDrops (P : Process) : Process :=
  { P with
    offer := fun size q l =>
      if q.bytes size + size l ≤ P.logCap then P.offer size q l
      else { q with dropped := q.dropped + 2 } }

@[expose]
def dropsWithRoom (P : Process) : Process :=
  { P with
    offer := fun size q l =>
      if q.bytes size + size l < P.logCap then P.offer size q l
      else { q with dropped := q.dropped + 1 } }

@[expose]
def evictsQueued (P : Process) : Process :=
  { P with
    offer := fun size q l =>
      if q.bytes size + size l ≤ P.logCap then P.offer size q l
      else { queue := q.queue.drop 1 ++ [(q.dropped + 1, l)], dropped := 0 } }

@[expose]
def notesNone (P : Process) : Process :=
  { P with take := fun q => (P.take q).map fun r => (Loop.Entry.dropped 0 :: r.1, r.2) }

end Process

@[expose]
def Effect.showsSaves {Plan : Type} : Effect Plan → Bool
  | .send _ (.saving ..) => true
  | _ => false

namespace Machine

@[expose]
def without {V Plan : Type} (drop : Effect Plan → Bool) (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.without drop M.step }

@[expose]
def restartsAttached {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      ((M.step s ev).1,
        (M.step s ev).2.filter (!·.restarts) ++
          match (M.step s ev).2.find? Effect.restarts with
          | some (.restart _ since) =>
            ((M.peers (M.step s ev).1).filter (·.attached)).map fun c => Effect.restart c.id since
          | _ => []) }

@[expose]
def restartsLate {V Plan : Type} (pushes takes : V → Nat) (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      ((M.step s ev).1,
        (M.step s ev).2.map fun e =>
          match e with
          | .restart id _ =>
            .restart id (pushes (M.screen (M.step s ev).1), takes (M.screen (M.step s ev).1))
          | e => e) }

@[expose]
def mutesScreen {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.mutesScreen M.step }

@[expose]
def forwardsRaw {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.forwardsRaw M.step }

@[expose]
def unanswering {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.unanswering M.step }

@[expose]
def screenBare {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.screenBare M.step }

@[expose]
def infoBare {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.infoBare M.step }

@[expose]
def infoCut {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.infoCut M.infoText M.step }

@[expose]
def infoDoneFirst {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.infoDoneFirst M.step }

@[expose]
def infoElsewhere {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.infoElsewhere M.step }

@[expose]
def statusUntold {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := Session.infoAt (fun s => (M.step s (.notified Session.clearStatus)).1) M.step,
    record := fun s => M.record (M.step s (.notified Session.clearStatus)).1,
    infoText := fun s => M.infoText (M.step s (.notified Session.clearStatus)).1 }

@[expose]
def textsScrubbed {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    record := fun s =>
      M.metadata s ++
        ((M.record s).drop (M.metadata s).length).map fun kv =>
          if Owned.textKeys.contains kv.1 then
            (kv.1, String.ofList (kv.2.toList.map Terminal.Render.scrub))
          else kv }

@[expose]
def historyBare {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.historyBare M.step }

@[expose]
def detachDeaf {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.detachDeaf M.step }

@[expose]
def upgradeDeaf {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.upgradeDeaf M.step }

@[expose]
def tickSaves {V Plan : Type} (M : Machine V Plan) : Machine V Plan where
  State := M.State × Bool
  boot vt fields metaKv := (M.boot vt fields metaKv, false)
  load bytes := (M.load bytes).map fun loaded => ((loaded.1, false), loaded.2)
  step s ev :=
    match ev with
    | .msg _ .detachAll =>
      (((M.step s.1 ev).1, s.2 || (M.step s.1 ev).2.any Effect.saves),
        (M.step s.1 ev).2.filter (!·.saves))
    | .tick _ =>
      (((M.step s.1 ev).1, false),
        (M.step s.1 ev).2 ++
          if s.2 && !(M.step s.1 ev).2.any Effect.saves then [.checkpoint] else [])
    | _ => (((M.step s.1 ev).1, s.2), (M.step s.1 ev).2)
  peers s := M.peers s.1
  snapshot s := M.snapshot s.1
  scan s := M.scan s.1
  status s := M.status s.1
  owned s := M.owned s.1
  saves s := M.saves s.1
  wake s := if s.2 then some 0 else M.wake s.1
  record s := M.record s.1
  metadata s := M.metadata s.1
  infoText s := M.infoText s.1
  outcomeFields := M.outcomeFields
  endingFields := M.endingFields
  bootVt := M.bootVt
  save s w := M.save s.1 w
  pack s w := M.pack s.1 w
  unpack bytes := (M.unpack bytes).map fun loaded => ((loaded.1, false), loaded.2)

@[expose]
def waitDeaf {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.waitDeaf M.step }

@[expose]
def failDeaf {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.failDeaf M.step }

@[expose]
def savesUntold {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with record := fun s => (M.record s).filter fun kv => !Saves.keys.contains kv.1 }

@[expose]
def tellsSaves {V Plan : Type} (start : Saves) (hear : Saves → Event → List (Effect Plan) → Saves)
    (M : Machine V Plan) : Machine V Plan
    where
  State := M.State × Saves
  boot vt fields metaKv := (M.boot vt fields metaKv, start)
  load bytes := (M.load bytes).map fun loaded => ((loaded.1, M.saves loaded.1), loaded.2)
  step s ev := (((M.step s.1 ev).1, hear s.2 ev (M.step s.1 ev).2), (M.step s.1 ev).2)
  peers s := M.peers s.1
  snapshot s := M.snapshot s.1
  scan s := M.scan s.1
  status s := M.status s.1
  owned s := M.owned s.1
  saves s := s.2
  wake s := M.wake s.1
  record s := (M.record s.1).filter (fun kv => !Saves.keys.contains kv.1) ++ s.2.fields
  metadata s := M.metadata s.1
  infoText s := M.infoText s.1
  outcomeFields := M.outcomeFields
  endingFields := M.endingFields
  bootVt := M.bootVt
  save s w := M.save s.1 w
  pack s w := M.pack s.1 w
  unpack bytes := (M.unpack bytes).map fun loaded => ((loaded.1, M.saves loaded.1), loaded.2)

@[expose]
def savesDeaf {V Plan : Type} (M : Machine V Plan) : Machine V Plan := tellsSaves {} Saves.deaf M

@[expose]
def savesSticky {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  tellsSaves {} Saves.sticky M

@[expose]
def savesSampled {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  tellsSaves {} Saves.sampled M

@[expose]
def savesRefreshed {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  tellsSaves {} Saves.refreshed M

@[expose]
def savesDatedAtAsk {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  tellsSaves {} Saves.datesAsks M

@[expose]
def savesAtBoot {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  tellsSaves { landed := some 0 } (fun v ev _ => v.hear ev) M

@[expose]
def savesUnshown {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := fun s ev => ((M.step s ev).1, (M.step s ev).2.filter (!·.showsSaves)) }

@[expose]
def savesUnshownAtAttach {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg _ (.attach ..) => ((M.step s ev).1, (M.step s ev).2.filter (!·.showsSaves))
      | ev => M.step s ev }

@[expose]
def savesShownEachTick {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .tick _ =>
        ((M.step s ev).1,
          (M.step s ev).2 ++
            ((M.peers (M.step s ev).1).filter (·.attached)).map fun p =>
              .send p.id (.saving (M.saves (M.step s ev).1).failed))
      | ev => M.step s ev }

@[expose]
def savesShownToAll {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      if (M.saves (M.step s ev).1).failed ≠ (M.saves s).failed then
        ((M.step s ev).1,
          (M.step s ev).2.filter (!·.showsSaves) ++
            (M.peers (M.step s ev).1).map fun p =>
              .send p.id (.saving (M.saves (M.step s ev).1).failed))
      else M.step s ev }

@[expose]
def savesShownStale {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      ((M.step s ev).1,
        (M.step s ev).2.map fun e =>
          match e with
          | .send to (.saving ..) => .send to (.saving (M.saves s).failed)
          | e => e) }

@[expose]
def savesShownAfterEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      if (M.saves (M.step s ev).1).failed ≠ (M.saves s).failed then
        ((M.step s ev).1,
          (M.step s ev).2.filter (!·.showsSaves) ++
            ((M.peers (M.step s ev).1).filter (·.attached)).map fun p =>
              .send p.id (.saving (M.saves (M.step s ev).1).failed))
      else M.step s ev }

@[expose]
def outputNotifies {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.outputNotifies M.step }

@[expose]
def forgetsProgress {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.forgetsProgress M.step }

@[expose]
def outlivesCommand {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.outlivesCommand M.status M.step }

@[expose]
def recordsAlways {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.recordsAlways M.step }

@[expose]
def tellsAlways {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.tellsAlways M.step }

@[expose]
def writesFirst {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.writesFirst M.step }

@[expose]
def broadcastsReplies {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.broadcastsReplies M.peers M.step }

@[expose]
def noticesDrops {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.noticesDrops M.peers M.step }

@[expose]
def cutsEvenly {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.cutsEvenly M.peers M.step }

@[expose]
def ungated {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with peers := fun s => (M.peers s).map fun c => { c with joined := false } }

@[expose]
def joinersRaw {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.joinersRaw M.peers M.step }

@[expose]
def redrawsResizes {V Plan : Type} (redraw : V → List UInt8) (M : Machine V Plan) :
    Machine V Plan := { M with step := Session.redrawsResizes M.client? M.screen redraw M.step }

@[expose]
def capturesAttached {V Plan : Type} (capture : V → List UInt8) (M : Machine V Plan) :
    Machine V Plan := { M with step := Session.capturesAttached M.client? M.screen capture M.step }

@[expose]
def closesFirst {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.closesFirst M.step }

@[expose]
def killExits {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.killExits M.step }

@[expose]
def stopsOnClose {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.stopsOnClose M.step }

@[expose]
def stopsAtEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.stopsAtEnd M.step }

@[expose]
def stopsOnTick {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.stopsOnTick M.step }

@[expose]
def exitsOnClose {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.exitsOnClose M.step }

@[expose]
def savesOnOutput {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.savesOnOutput M.step }

@[expose]
def dropsOnFailure {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.dropsOnFailure M.step }

@[expose]
def notesEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.notes (fun _ ev => (ev.ends true).isSome) endNotice M.step }

@[expose]
def notesKill {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.notes (fun s ev => ev.kills (M.client? s)) killNotice M.step }

@[expose]
def notesClose {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.notes (fun s ev => ev.leaves (M.client? s)) closeNotice M.step }

@[expose]
def watcherSizes {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.watcherSizes M.step }

@[expose]
def rewritten {V Plan : Type} (P : Process) (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.rewritten (fun s => M.boot (M.screen s) (P.started "attach") []) M.step }

@[expose]
def resets {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := fun s _ => (M.boot (M.screen s) [] [], []) }

@[expose]
def reboots {V Plan : Type} (vt : V) (M : Machine V Plan) : Machine V Plan :=
  { M with step := fun _ _ => (M.boot vt [] [], []) }

@[expose]
def rings {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := fun s _ => M.step s (.ptyOut [0x07]) }

@[expose]
def oversends {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := fun s _ => (s, [.send 0 (.output (List.replicate (Wire.maxPayload + 1) 0))]) }

@[expose]
def resizesTwice {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := fun s _ => (s, [.resizePty 1 1, .resizePty 1 1]) }

@[expose]
def repliesLate {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.repliesLate M.step }

@[expose]
def watchesUnsized {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with peers := Session.watchesUnsized M.peers }

@[expose]
def stopsOnMalformed {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.stopsOnMalformed M.step }

@[expose]
def writesAll {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with peers := fun s => (M.peers s).map fun c => { c with mode := .writable } }

@[expose]
def resizesPtyOnly {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.resizesPtyOnly M.step }

@[expose]
def typingUnsized {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.typingUnsized M.step }

@[expose]
def resizesOwnerOnly {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg id (.resize cols rows) =>
        if (M.client? s id).any (·.attached) && !(Size.owner (M.peers s)).any (·.id == id) then
          ((M.step s (.msg id (.resize cols rows))).1,
            (M.step s (.msg id (.resize cols rows))).2.filter (!·.resizes))
        else M.step s (.msg id (.resize cols rows))
      | ev => M.step s ev }

@[expose]
def sizeKept {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .closed id => ((M.step s (.closed id)).1, (M.step s (.closed id)).2.filter (!·.resizes))
      | .malformed id =>
        ((M.step s (.malformed id)).1, (M.step s (.malformed id)).2.filter (!·.resizes))
      | ev => M.step s ev }

@[expose]
def heirFirst {V Plan : Type} (cols rows : V → Nat) (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .closed id =>
        ((M.step s (.closed id)).1,
          (M.step s (.closed id)).2.flatMap fun e =>
            if e.resizes then
              ((((M.peers s).find? fun c => c.id != id && Size.sizes c).bind fun c =>
                      Size.next (cols (M.screen s), rows (M.screen s)) c.cols c.rows).map
                  fun size => Effect.resizePty (UInt32.ofNat size.1) (UInt32.ofNat size.2)).toList
            else [e])
      | ev => M.step s ev }

@[expose]
def notesUnknown {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.notes (fun _ ev => ev.isUnknown) unknownNotice M.step }

@[expose]
def endsOnLoad {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with load := Session.endsOnLoad M.step M.load }

@[expose]
def unreported {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with record := fun _ => [] }

@[expose]
def counted {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with record := fun s => [("title", toString (M.peers s).length)] }

@[expose]
def windowed {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with status := Seen.windowed M.record M.status }

@[expose]
def errorWorks {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with status := Seen.errorWorks M.status }

@[expose]
def pauseWorks {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with status := Seen.pauseWorks M.status }

@[expose]
def restWorks {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with status := Seen.restWorks M.owned M.status }

@[expose]
def anyOutput {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with status := Seen.anyOutput M.record M.status }

@[expose]
def neverAsks {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with status := Seen.neverAsks M.status }

@[expose]
def hidesFields {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with record := fun s => (M.record s).filter fun kv => !recordField kv.1 }

@[expose]
def omits {V Plan : Type} (key : String) (M : Machine V Plan) : Machine V Plan :=
  { M with record := fun s => (M.record s).filter (·.1 != key) }

@[expose]
def unobserved {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.unobserved M.step }

@[expose]
def unnotified {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.unnotified M.step }

@[expose]
def peeks {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.peeks M.step }

@[expose]
def notesCapture {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.notes (fun _ ev => ev.captures) captureNotice M.step }

@[expose]
def ringsOnClose {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.notes (fun s ev => ev.leaves (M.client? s)) [0x07] M.step }

@[expose]
def saysStarting {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    boot := fun vt fields metadata =>
      (M.step (M.boot vt fields metadata) (.notified startingNote)).1 }

@[expose]
def dropsMetadata {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with metadata := fun _ => [] }

@[expose]
def fieldsFirst {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with record := fun s => M.own s ++ M.record s }

@[expose]
def hidesMetadata {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with metadata := fun s => if seenBy (M.peers s) then [] else M.metadata s }

@[expose]
def savedUnknown {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    endingFields := fun e => M.endingFields (if e = .saved 15 then .program .unknown else e) }

@[expose]
def silent {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with outcomeFields := fun _ => [] }

@[expose]
def turnsAway {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .connected id => if (M.peers s).isEmpty then M.step s ev else (s, [.close id])
      | _ => M.step s ev }

@[expose]
def overfull {V Plan : Type} (cols : V → Nat) (M : Machine V Plan) : Machine V Plan :=
  { M with
    snapshot := fun s =>
      { M.snapshot s with
        fields := if cols (M.screen s) = 80 then [] else List.replicate (maxFields + 1) ("", "") } }

@[expose]
def polls {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with wake := fun _ => some 0 }

@[expose]
def neverWakes {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with wake := fun _ => none }

@[expose]
def cleanBoot {V Plan : Type} (M : Machine V Plan) : Machine V Plan where
  State := M.State × Bool
  boot vt fields metaKv := (M.boot vt fields metaKv, false)
  load bytes := (M.load bytes).map fun loaded => ((loaded.1, true), loaded.2)
  step s ev :=
    match ev, s.2 with
    | .tick _, false => (s, [])
    | ev, _ => (((M.step s.1 ev).1, true), (M.step s.1 ev).2)
  peers s := M.peers s.1
  snapshot s := M.snapshot s.1
  scan s := M.scan s.1
  status s := M.status s.1
  owned s := M.owned s.1
  saves s := M.saves s.1
  wake s := if s.2 then M.wake s.1 else none
  record s := M.record s.1
  metadata s := M.metadata s.1
  infoText s := M.infoText s.1
  outcomeFields := M.outcomeFields
  endingFields := M.endingFields
  bootVt := M.bootVt
  save s w := M.save s.1 w
  pack s w := M.pack s.1 w
  unpack bytes := (M.unpack bytes).map fun loaded => ((loaded.1, true), loaded.2)

@[expose]
def rebuilt {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with save := fun s w => M.save (M.boot (M.screen s) (M.own s) []) w }

@[expose]
def dropsOwed {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    save := fun s w => M.save s { w with conns := w.conns.map fun c => { c with owed := [] } } }

@[expose]
def closesAsker {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    load := fun bytes => (M.load bytes).map fun r => ((M.step r.1 (.closed r.2.asker)).1, r.2) }

@[expose]
def resumesHanded {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    load := fun bytes =>
      (M.load bytes).map fun r => (M.boot (M.screen r.1) (M.own r.1) (M.metadata r.1), r.2) }

@[expose]
def neverSaves {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with save := fun _ _ => none }

@[expose]
def packsNone {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with pack := fun _ _ => none }

@[expose]
def unpacksNone {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with unpack := fun _ => none }

@[expose]
def savesBetween {V Plan : Type} (between : V → Bool) (M : Machine V Plan) : Machine V Plan :=
  { M with save := fun s w => if between (M.screen s) then M.save s w else none }

@[expose]
def cancelsBegun {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with load := fun bytes => (M.load bytes).map fun r => ((M.step r.1 (.ptyOut [0x18])).1, r.2) }

@[expose]
def unversioned {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    load := fun bytes =>
      M.load
        (Handoff.header Handoff.version ++ bytes.drop (Handoff.header Handoff.version).length) }

@[expose]
def staleHeader {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    save := fun s w =>
      (M.save s w).map fun bytes => Handoff.header 3 ++ bytes.drop (Handoff.header 3).length }

@[expose]
def bootsBlank {V Plan : Type} (vt : V) (M : Machine V Plan) : Machine V Plan :=
  { M with bootVt := fun _ => vt }

@[expose]
def freshFrom {V Plan : Type} (vt : V) (M : Machine V Plan) : Machine V Plan :=
  { M with bootVt := fun restored => (restored.map fun v => M.bootVt (some v)).getD vt }

@[expose]
def resumesAsLeft {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with bootVt := fun restored => restored.getD (M.bootVt none) }

@[expose]
def dirless {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with snapshot := fun s => { M.snapshot s with cwd := "" } }

@[expose]
def forgetsFields {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with boot := fun vt _ metadata => M.boot vt [] metadata }

@[expose]
def bootsFresh {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with boot := fun _ fields metadata => M.boot (M.bootVt none) fields metadata }

@[expose]
def bootsAfter {V Plan : Type} (out : List UInt8) (M : Machine V Plan) : Machine V Plan :=
  { M with boot := fun vt fields metadata => (M.step (M.boot vt fields metadata) (.ptyOut out)).1 }

@[expose]
def escapedInfo {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with infoText := fun _ => [0x1B] }

@[expose]
def infoNone {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := Session.infoBare M.step, infoText := fun _ => [] }

@[expose]
def stopsAfterEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg _ .kill => ((M.step s ev).1, .stopProgram :: (M.step s ev).2)
      | _ => M.step s ev }

@[expose]
def leavesRunning {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg id m =>
        ((M.step s (.msg id m)).1,
          if (M.step s (.msg id m)).2.any Effect.drops then
            (M.step s (.msg id m)).2.filter (!Effect.stops ·)
          else (M.step s (.msg id m)).2)
      | _ => M.step s ev }

@[expose]
def savesAfterEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .tick _ => ((M.step s ev).1, (M.step s ev).2 ++ [.checkpoint])
      | _ => M.step s ev }

@[expose]
def untoldAfterEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg _ .wait => ((M.step s ev).1, [])
      | _ => M.step s ev }

@[expose]
def upgradesAfterEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg id (.upgrade exe) => ((M.step s ev).1, [.upgrade id exe])
      | _ => M.step s ev }

@[expose]
def exitsAgain {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .childExited _ => ((M.step s ev).1, (M.step s ev).2 ++ [.exit])
      | _ => M.step s ev }

@[expose]
def answersTyped {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg id .typed => ((M.step s ev).1, (M.step s ev).2 ++ [.send id .done])
      | _ => M.step s ev }

@[expose]
def focusesAfterEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg _ (.attach ..) => ((M.step s ev).1, (M.step s ev).2 ++ [.writePty focusIn])
      | _ => M.step s ev }

@[expose]
def resizesAfterEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg _ (.attach _ cols rows) => ((M.step s ev).1, .resizePty cols rows :: (M.step s ev).2)
      | _ => M.step s ev }

@[expose]
def silentAfterEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg _ .info => ((M.step s ev).1, [])
      | _ => M.step s ev }

@[expose]
def killsUntold {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg id .kill => ((M.step s ev).1, (M.step s ev).2.filter (!Effect.sendsTo id ·))
      | _ => M.step s ev }

@[expose]
def dropsAtAttach {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg _ (.attach ..) => ((M.step s ev).1, (M.step s ev).2 ++ [.dropCheckpoint])
      | _ => M.step s ev }

@[expose]
def dropsInterrupted {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .childExited (.signaled _) =>
        if (M.peers s).any (·.attached) then
          ((M.step s ev).1, (M.step s ev).2.map fun e => if e.saves then .dropCheckpoint else e)
        else M.step s ev
      | _ => M.step s ev }

@[expose]
def dropsUnknown {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .childExited .unknown =>
        if (M.peers s).any (·.attached) then
          ((M.step s ev).1, (M.step s ev).2.map fun e => if e.saves then .dropCheckpoint else e)
        else M.step s ev
      | _ => M.step s ev }

@[expose]
def refusesResize {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg id (.resize ..) =>
        ((M.step s ev).1, [.send id (.err "the session ended".toUTF8.toList)])
      | _ => M.step s ev }

@[expose]
def refusesUpgrade {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg id (.upgrade _) =>
        ((M.step s ev).1, [.send id (.err "the session ended".toUTF8.toList)])
      | _ => M.step s ev }

end Machine

end Linger.Session
