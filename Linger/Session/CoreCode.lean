module

public import Os.CoreSpec
public import Linger.Session.CoreCode.Wire
public import Linger.Session.CoreCode.Record
import Terminal.CoreCode.Ops
public import Terminal.CoreCode.Vt
public import Terminal.CoreCode.Replay
import Linger.Session.CoreCode.Build
import Terminal.CoreCode.Mediation
import Terminal.CoreCode.Render

public section

namespace Linger.Session

open Terminal
open Linger.Session.Wire (Msg)
open Terminal.Replay (Plan)

def outputChunk : Nat := 65536

def pollTimeout (now : Nat) (deadlines : List Nat) : Int32 :=
  (deadlines.min?.map fun due => Int32.ofNat (min (due - now) 2147483647)).getD (-1)

def Offloop.ask {R W : Type} (o : Offloop R W) (w : W) : Offloop R W × Option W :=
  if o.running.isSome then ({ o with waiting := some w }, none) else (o, some w)

def Offloop.done {R W : Type} (o : Offloop R W) : Offloop R W × Option W := ({}, o.waiting)

def infoReplyCap : Nat := 1048576

structure StateRec where
  vt : Vt.Vt
  scan : Terminal.Mediation.Scan := .ground
  clients : List Peer := []
  fields : List (String × String) := []
  metaKv : List (String × String) := []
  private ended : Option (Ending × Bool) := none
  private dirty : Bool := false
  private lastCkptMs : Nat := 0
  private attachSeq : Nat := 0
  private outSeq : Nat := 0
  private lookSeq : Nat := 0
  private asking : Bool := false
  private notice : Option (List UInt8) := none
  private running : Option Mediation.Cmdline := none
  private finished : Option Finished := none
  private tickOutSeq : Nat := 0
  private lastOutMs : Option Nat := none
  private observed : Option Observation := none
  private ready : Bool := false
  private status : Option (List UInt8) := none
  private unseenLines : Bool := false
  private progress : Option Mediation.Progress := none
  private told : Saves := {}

abbrev State : Type := StateRec

def State.terminal (s : State) : Vt.Vt := s.vt

@[expose]
def State.peers (s : State) : List Peer := s.clients

def State.fieldList (s : State) : List (String × String) := s.fields

def State.metadata (s : State) : List (String × String) := s.metaKv

def snapshot (s : State) : Checkpoint.Ckpt Vt.Vt :=
  { vt := s.terminal, cwd := (s.metaKv.lookup "start_dir").getD "", fields := s.fieldList }

def State.scanner (s : State) : Mediation.Scan := s.scan

def State.commands (s : State) : Commands := { running := s.running, finished := s.finished }

def State.owned (s : State) : Owned :=
  { title := s.vt.windowTitle, asks := s.asking, notice := s.notice, commands := s.commands,
    observed := s.observed, ready := s.ready, status := s.status, progress := s.progress }

def State.saves (s : State) : Saves := s.told

def State.boot (vt : Vt.Vt) (fields : List (String × String)) (metaKv : List (String × String)) :
    State :=
  { vt, fields := (fields.filter (recordField ·.1)).take maxFields, metaKv, dirty := true }

def bootVt (restored : Option Vt.Vt) : Vt.Vt :=
  (restored.map (renewed Terminal.ops)).getD (Vt.Vt.init 80 24)

private def chunksOf {α : Type} (n : Nat) (l : List α) : List (List α) :=
  if _h : l.length ≤ n ∨ n = 0 then [l]
  else
    let rest := chunksOf n (l.drop n)
    l.take n :: rest
termination_by l.length
decreasing_by simp only [List.length_drop]; omega

private def oscRun : List UInt8 → Nat → Option Nat
  | [], _ => none
  | b :: rest, n =>
    if b == 0x07 then if n + 1 ≤ outputChunk then some (n + 1) else none
    else
      if b == 0x1B then
        if rest.head? == some 0x5C && n + 2 ≤ outputChunk then some (n + 2) else none
      else if b == 0x18 || b == 0x1A || outputChunk < n + 1 then none else oscRun rest (n + 1)

private def unitRest (l : List UInt8) : Nat :=
  match l with
  | 0x1B :: 0x5D :: rest => (oscRun rest 2).getD 1 - 1
  | b :: rest =>
    if 0xC0 ≤ b then ((rest.take 3).takeWhile fun x => 0x80 ≤ x && x ≤ 0xBF).length else 0
  | [] => 0

private def frameLen (l : List UInt8) (budget taken : Nat) : Nat :=
  match l with
  | [] => taken
  | b :: rest =>
    if 1 + unitRest (b :: rest) ≤ budget then
      frameLen ((b :: rest).drop (1 + unitRest (b :: rest))) (budget - (1 + unitRest (b :: rest)))
        (taken + (1 + unitRest (b :: rest)))
    else taken
termination_by l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

private def frames (bytes : List UInt8) : List (List UInt8) :=
  if bytes.length ≤ outputChunk then [bytes]
  else
    bytes.take (max 1 (frameLen bytes outputChunk 0)) ::
      frames (bytes.drop (max 1 (frameLen bytes outputChunk 0)))
termination_by bytes.length
decreasing_by simp only [List.length_drop]; omega

@[expose]
def State.client? (s : State) (id : Nat) : Option Peer := s.clients.find? (·.id == id)

private def State.setClient (s : State) (c : Peer) : State :=
  { s with clients := s.clients.map (fun c' => if c'.id == c.id then c else c') }

private def State.nextSeq (s : State) : Nat :=
  s.clients.foldl (fun n c => max n (c.seq + 1)) s.attachSeq

private def State.dropClient (s : State) (id : Nat) : State :=
  { s with clients := s.clients.filter (·.id != id) }

def focusReport (focused : Bool) : List UInt8 := [0x1B, 0x5B, if focused then 0x49 else 0x4F]

def State.focused (s : State) : Bool := s.clients.any (fun c => c.attached && c.mode == .writable)

private def focusEffects (typist before : Bool) (s : State) : List (Effect Plan) :=
  if typist && before != s.focused && s.vt.getModes.focusEvents then
    [.writePty (focusReport s.focused)]
  else []

private def detachEvery (s : State) : State :=
  { s with clients := s.clients.map fun c => { c with attached := false } }

private def State.detachSaves (s : State) : Bool :=
  s.ended.isNone && s.dirty && s.clients.any (·.attached)

private def dropConnection (s : State) (id : Nat) : State × List (Effect Plan) :=
  let hadAttached := s.clients.any (fun c => c.id == id && c.attached)
  let s' := s.dropClient id
  let focus := focusEffects ((s.client? id).any (·.mode == .writable)) s.focused s'
  if s.dirty && hadAttached && s'.clients.all (fun c => !c.attached) then
    ({ s' with dirty := false }, focus ++ [.checkpoint])
  else (s', focus)

private def unseen (s : State) : Bool := s.unseenLines

private def behind (s : State) : Nat := s.outSeq - s.lookSeq

private def hearMark (heard : Option Mediation.Cmdline × Option Finished) :
    Mediation.Mark → Option Mediation.Cmdline × Option Finished
  | .prompt => (none, heard.2)
  | .input => heard
  | .runs cmdline => (some cmdline, none)
  | .finished status =>
    match heard.1 with
    | some cmdline => (none, some ⟨cmdline, status⟩)
    | none => heard

private def State.ticked (s : State) (now : Nat) : State :=
  let lastOut := if s.tickOutSeq < s.outSeq then some now else s.lastOutMs
  { s with
    lastOutMs := lastOut, tickOutSeq := s.outSeq }

def State.nextTick (s : State) : Option Nat :=
  if s.dirty then some (s.lastCkptMs + ckptIntervalMs) else none

def State.seen (s : State) : Seen :=
  { progress := s.progress, running := s.running.isSome, unseen := unseen s, asks := s.asking }

def progressText : Option Mediation.Progress → String
  | some .normal => "normal"
  | some .error => "error"
  | some .indeterminate => "indeterminate"
  | some .paused => "paused"
  | none => "none"

def titleFields (title : String) : List (String × String) :=
  if title.isEmpty then [] else [("title", title)]

def noticeFields (notice : Option (List UInt8)) : List (String × String) :=
  match notice.bind noticeText with
  | some text => if text.isEmpty then [] else [("notice", text)]
  | none => []

def finishedFields : Option Finished → List (String × String)
  | none => []
  | some f =>
    ((cmdlineText f.cmdline).map (("lastcmd", ·))).toList ++
      (f.status.map (("lastexit", toString ·))).toList

def presentFields (observed : Option Observation) (lastOutMs : Option Nat) :
    List (String × String) :=
  match observed with
  | none => []
  | some o =>
    (match lastOutMs with
      | some t =>
        [("idle", toString ((o.nowMs - t) / 1000)),
          ("lastout", toString (o.wallS - (o.nowMs - t) / 1000))]
      | none => []) ++
      (if o.login then [("login", "true")] else []) ++
      (match o.foreground with
      | some fg =>
        [("fg", String.intercalate " " fg.argv), ("fgpid", toString fg.pid), ("fgdir", fg.dir)]
      | none => []) ++
      match o.echo with
      | some echo => [("echo", toString echo)]
      | none => []

def notifiedFields (ready : Bool) (status : Option (List UInt8)) : List (String × String) :=
  [("ready", toString ready)] ++
    match status.bind noticeText with
    | some text => if text.isEmpty then [] else [("status_text", text)]
    | none => []

def infoFields (s : State) : List (String × String) :=
  s.metaKv ++ [("clients", toString (s.clients.filter (·.attached)).length)] ++
    [("wire", toString Wire.protocol), ("version", Terminal.Mediation.versionNumber),
      ("build", toString Build.number), ("handoff", toString Handoff.version),
      ("renames", "true")] ++
    [("unseen", toString (unseen s)), ("running", toString s.running.isSome),
      ("asks", toString s.asking), ("behind", toString (behind s)),
      ("progress", progressText s.progress)] ++
    [("cols", toString s.vt.colCount), ("rows", toString s.vt.rowCount),
      ("cursorx", toString s.vt.cursorPos.1), ("cursory", toString s.vt.cursorPos.2),
      ("alt", toString s.vt.inAlt), ("outseq", toString s.outSeq)] ++
    s.told.fields ++
    (match s.ended with
    | some ended => endingFields ended.1 ++ [("kept", toString ended.2)]
    | none => []) ++
    titleFields s.owned.title ++
    noticeFields s.owned.notice ++
    finishedFields s.owned.commands.finished ++
    presentFields s.owned.observed s.lastOutMs ++
    notifiedFields s.owned.ready s.owned.status ++
    s.fields.filter (recordField ·.1)

def infoText (s : State) : List UInt8 :=
  (infoFields s).flatMap
    (fun (k, v) =>
      Render.utf8s (k.toList.map Render.textChar) ++ [0x09] ++
        Render.utf8s (v.toList.map Render.textChar) ++
        [0x0A])

private def Peer.sizes (c : Peer) : Bool :=
  c.attached && c.mode == .writable && c.cols != 0 && c.rows != 0

private def sizeOwner (s : State) : Option Peer :=
  (s.clients.filter (·.sizes)).foldl
    (fun best c =>
      match best with
      | none => some c
      | some b => if c.seq ≥ b.seq then some c else some b)
    none

private def resize (s : State) (cols rows : UInt32) : State × List (Effect Plan) :=
  if
      (s.vt.colCount == cols.toNat && s.vt.rowCount == rows.toNat) ||
        (s.vt.colCount == Vt.clampDim cols.toNat && s.vt.rowCount == Vt.clampDim rows.toNat) then
    (s, [])
  else
    let vt := s.vt.resize cols.toNat rows.toNat
    ({ s with
        vt, dirty := true },
      .resizePty (UInt32.ofNat vt.colCount) (UInt32.ofNat vt.rowCount) ::
        (s.clients.filter Peer.follows).map fun c => .restart c.id (s.vt.pushes, s.vt.takes))

private def resizeOwned (s : State) (c : Peer) : State × List (Effect Plan) :=
  if c.sizes && (sizeOwner s).any (·.id == c.id) then resize s c.cols c.rows else (s, [])

private def controlResize (s : State) (c : Peer) (cols rows : UInt32) :
    State × List (Effect Plan) :=
  if (sizeOwner s).isSome then
    (s, [.send c.id (.err "an attached client owns the size".toUTF8.toList)])
  else
    if cols == 0 || rows == 0 then (s, [.send c.id (.err "size must be nonzero".toUTF8.toList)])
    else
      let r := resize s cols rows
      (r.1, r.2 ++ [.send c.id .done])

private def inherit (s t : State) (id : Nat) : State × List (Effect Plan) :=
  if s.ended.isNone && (sizeOwner s).any (·.id == id) then
    match sizeOwner t with
    | some c => resize t c.cols c.rows
    | none => (t, [])
  else (t, [])

private def closeClient (s : State) (id : Nat) : State × List (Effect Plan) :=
  let r := dropConnection s id
  let h := inherit s r.1 id
  (h.1, r.2 ++ h.2)

private def freshen (s : State) (c : Peer) : State × Peer × List (Effect Plan) :=
  let c := { c with seq := s.nextSeq }
  let s := { s.setClient c with attachSeq := s.nextSeq + 1 }
  let r := if c.sizes then resize s c.cols c.rows else (s, [])
  (r.1, c, r.2)

private def outputMsgs (id : Nat) (bytes : List UInt8) : List (Effect Plan) :=
  (frames bytes).map (fun c => .send id (.output c))

private def infoMsgs (id : Nat) (bytes : List UInt8) : List (Effect Plan) :=
  if bytes.length > infoReplyCap then [.send id (.err Wire.infoRefusal)]
  else (chunksOf outputChunk bytes).map (fun c => .send id (.infoReply c)) ++ [.send id .done]

private def outFrames (bytes : List UInt8) : List (List UInt8) :=
  if bytes.isEmpty then [] else frames bytes

private def broadcast (s : State) (bytes after : List UInt8) : List (Effect Plan) :=
  s.clients.filter (·.attached) |>.flatMap fun c =>
    (if c.joined then outFrames after else outFrames bytes).map fun frame =>
      .send c.id (.output frame)

def showSaves (s : State) (told : Saves) : List (Effect Plan) :=
  if s.ended = none ∧ told.flags ≠ s.told.flags then
    s.clients.filter (·.attached) |>.map fun c => .send c.id (.saving told.failed told.late)
  else []

private def onMsg (s : State) (c : Peer) (m : Msg) : State × List (Effect Plan) :=
  match m with
  | .attach mode cols rows =>
    if c.attached then (s, [.send c.id (.err "already attached".toUTF8.toList)])
    else
      let typist := mode == .writable
      let before := s.focused
      let c :=
        { c with
          attached := true, mode, seq := s.nextSeq, cols, rows, joined := Output.passes s.scan }
      let s :=
        { s.setClient c with
          attachSeq := s.nextSeq + 1, lookSeq := s.outSeq, asking := false, notice := none,
          finished := none, unseenLines := false }
      match s.ended with
      | some ended =>
        (s,
          .send c.id (Outbox.sized Vt.Vt.colCount Vt.Vt.rowCount s.vt) ::
            .replay c.id (Replay.start s.vt) :: ended.1.told.map (Effect.send c.id))
      | none =>
        let (s, effs) := resizeOwned s c
        (s,
          effs ++ focusEffects typist before s ++
            [.send c.id (Outbox.sized Vt.Vt.colCount Vt.Vt.rowCount s.vt),
              .replay c.id (Replay.start s.vt), .send c.id (.saving s.told.failed s.told.late)])
  | .typed =>
    if s.ended.isNone && c.attached && c.mode == .writable then
      let r := freshen s c
      (r.1, r.2.2)
    else (s, [])
  | .resize cols rows =>
    match s.ended with
    | some ended =>
      if c.attached then
        (s.setClient
            { c with
              cols, rows },
          [])
      else (s, ended.1.told.map (Effect.send c.id))
    | none =>
      if c.attached then
        let r :=
          freshen s
            { c with
              cols, rows }
        (r.1, r.2.2)
      else controlResize s c cols rows
  | .detachAll =>
    if c.mode == .readOnly then (s, [.send c.id (.err "read-only".toUTF8.toList)])
    else
      let t := detachEvery s
      ({ t with dirty := s.dirty && !s.detachSaves },
        (if s.ended.isSome then [] else focusEffects true s.focused t) ++
          (if s.detachSaves then [.checkpoint] else []) ++
          (s.clients.filter (·.attached) |>.flatMap
            (fun c' => [Effect.send c'.id .detached, .close c'.id])) ++
          [.send c.id .done])
  | .kill =>
    if c.mode == .readOnly then (s, [.send c.id (.err "read-only".toUTF8.toList)])
    else
      match s.ended with
      | some ended =>
        ({ s with ended := some (ended.1, false) },
          (if ended.1.outlived then [.stopProgram] else []) ++
            [.dropCheckpoint, .dropFinalScreen] ++
            ended.1.told.map (Effect.send c.id) ++
            [.close c.id])
      | none => (s, [.stopProgram, .close c.id])
  | .info => (s, infoMsgs c.id (infoText s))
  | .history =>
    if c.attached then (s, [.send c.id (.err "attached".toUTF8.toList)])
    else (s, outputMsgs c.id (Render.history s.vt) ++ [.send c.id .done])
  | .screen =>
    if c.attached then (s, [.send c.id (.err "attached".toUTF8.toList)])
    else
      ({ s with
          lookSeq := s.outSeq, asking := false, notice := none, finished := none,
          unseenLines := false },
        outputMsgs c.id (Render.screenText s.vt) ++ [.send c.id .done])
  | .wait =>
    match s.ended with
    | some ended => (s, ended.1.told.map (Effect.send c.id))
    | none => (s.setClient { c with waiting := true }, [])
  | .upgrade exe =>
    if c.mode == .readOnly then (s, [.send c.id (.err "read-only".toUTF8.toList)])
    else
      if c.attached then (s, [.send c.id (.err "attached".toUTF8.toList)])
      else
        match s.ended with
        | some ended => (s, ended.1.told.map (Effect.send c.id))
        | none => (s, [.upgrade c.id exe])
  | .output _ | .ended _ | .saved _ | .infoReply _ | .done | .err _ | .missed _ _ | .sized _ _ |
    .saving _ _ | .detached | .offer _ => (s, [])
  | .unknown _ _ => (s, [.send c.id (.err "unknown message".toUTF8.toList)])

private def conclude (s : State) (ending : Ending) (keep : Bool) : State × List (Effect Plan) :=
  let flushed := Terminal.Mediation.finish s.scanner
  let flush := broadcast s flushed.1 (Terminal.Mediation.finish (Output.outside s.scanner)).1
  let notify :=
    s.clients.filter (fun c => c.attached || c.waiting) |>.flatMap
      (fun c => ending.told.map (Effect.send c.id))
  let closes := s.clients.map (fun c => Effect.close c.id)
  ({ s with
      ended := some (ending, keep), scan := flushed.2,
      clients := s.clients.map fun c => { c with joined := false } },
    flush ++ notify ++ closes ++
      [.record ending.record, if keep then .checkpoint else .dropCheckpoint, .exit])

private def flushOnly (s : State) : List (Effect Plan) :=
  broadcast s (Terminal.Mediation.finish s.scanner).1
    (Terminal.Mediation.finish (Output.outside s.scanner)).1

def step (s : State) (ev : Event) : State × List (Effect Plan) :=
  match ev with
  | .connected id =>
    if s.clients.any (·.id == id) then (s, [])
    else ({ s with clients := s.clients ++ [{ id }] }, [])
  | .msg id m =>
    match s.client? id with
    | none => (s, [])
    | some c => onMsg s c m
  | .malformed id =>
    match s.client? id with
    | none => (s, [])
    | some _ =>
      let r := closeClient s id
      (r.1, .close id :: if s.ended.isSome then [] else r.2)
  | .closed id =>
    let r := closeClient s id
    (r.1, if s.ended.isSome then [] else r.2)
  | .ptyOut chunk =>
    let r := Terminal.Mediation.feed s.vt s.scan chunk
    let gated := s.clients.any (·.joined)
    let outside := if gated then Terminal.Mediation.feed s.vt (Output.outside s.scan) chunk else r
    ({ s with
        vt := r.vt, scan := r.scan, dirty := true, outSeq := s.outSeq + 1,
        clients :=
          if gated then
            s.clients.map fun c => { c with joined := c.joined && outside.scan != r.scan }
          else s.clients,
        lookSeq := if s.clients.any (·.attached) then s.outSeq + 1 else s.lookSeq,
        asking := !s.clients.any (·.attached) && (s.asking || r.asks),
        notice := if s.clients.any (·.attached) then none else r.notice.or s.notice,
        running := (r.marks.foldl hearMark (s.running, s.finished)).1,
        finished :=
          if s.clients.any (·.attached) then none
          else (r.marks.foldl hearMark (s.running, s.finished)).2,
        progress := r.progress.getD s.progress,
        unseenLines := !s.clients.any (·.attached) && (s.unseenLines || r.lines) },
      (if r.replies.isEmpty || s.ended.isSome then [] else [.writePty r.replies]) ++
        broadcast s r.visible outside.visible)
  | .childExited outcome =>
    let ended := s.ended.getD (.program outcome, !seenBy s.clients || outcome.interrupts)
    let r := conclude s ended.1 ended.2
    (r.1, if s.ended.isSome then flushOnly s else .finalScreen :: r.2)
  | .stopped outcome =>
    let ended := s.ended.getD (.program outcome, false)
    let r := conclude s ended.1 ended.2
    (r.1, if s.ended.isSome then flushOnly s else r.2)
  | .signal signal =>
    let ended := s.ended.getD (.saved signal, true)
    let r := conclude s ended.1 ended.2
    (r.1, if s.ended.isSome then flushOnly s else .hangUp :: r.2)
  | .tick now =>
    if s.dirty && now ≥ s.lastCkptMs + ckptIntervalMs then
      ({ s.ticked now with
          dirty := false, lastCkptMs := now },
        if s.ended.isSome then [] else [.checkpoint])
    else (s.ticked now, [])
  | .observed observation => ({ s with observed := some observation }, [])
  | .checkpointFailed =>
    ({ s with
        dirty := true, told := s.told.hear .checkpointFailed },
      showSaves s (s.told.hear .checkpointFailed))
  | .notified datagram =>
    ({ s with
        ready := s.ready || Notify.ready [datagram],
        status := (Notify.status [datagram]).or s.status },
      [])
  | .checkpointSaved wallS =>
    ({ s with told := s.told.hear (.checkpointSaved wallS) },
      showSaves s (s.told.hear (.checkpointSaved wallS)))
  | .checkpointLate =>
    ({ s with told := s.told.hear .checkpointLate }, showSaves s (s.told.hear .checkpointLate))

def stepInPlace (s : State) (ev : Event) : State × List (Effect Plan) :=
  match ev with
  | .ptyOut chunk =>
    if s.clients.any (·.joined) then step s (.ptyOut chunk)
    else
      let vt := s.vt
      let s := { s with vt := Terminal.Vt.Vt.init 1 1 }
      let r := Terminal.Mediation.feed vt s.scan chunk
      ({ s with
          vt := r.vt, scan := r.scan, dirty := true, outSeq := s.outSeq + 1,
          lookSeq := if s.clients.any (·.attached) then s.outSeq + 1 else s.lookSeq,
          asking := !s.clients.any (·.attached) && (s.asking || r.asks),
          notice := if s.clients.any (·.attached) then none else r.notice.or s.notice,
          running := (r.marks.foldl hearMark (s.running, s.finished)).1,
          finished :=
            if s.clients.any (·.attached) then none
            else (r.marks.foldl hearMark (s.running, s.finished)).2,
          progress := r.progress.getD s.progress,
          unseenLines := !s.clients.any (·.attached) && (s.unseenLines || r.lines) },
        (if r.replies.isEmpty || s.ended.isSome then [] else [.writePty r.replies]) ++
          broadcast s r.visible r.visible)
  | ev => step s ev

@[csimp]
theorem step_eq_stepInPlace : @step = @stepInPlace := by
  funext s ev
  cases ev with
  | ptyOut chunk =>
    simp only [stepInPlace]
    split
    · rfl
    · rename_i none
      simp only [step, none]
      rfl
  | _ => rfl

private theorem focused_dropClient (s : State) (id : Nat) (h : (s.dropClient id).focused = true) :
    s.focused = true := by
  simp only [State.focused, State.dropClient, List.any_eq_true, List.mem_filter] at h ⊢
  obtain ⟨c, ⟨hc, _⟩, hf⟩ := h
  exact ⟨c, hc, hf⟩

theorem closed_effects (s : State) (id : Nat) :
    ∀ eff ∈ (step s (.closed id)).2,
      eff = .checkpoint ∨
        eff = .writePty (focusReport false) ∨
        (∃ cols rows, eff = .resizePty cols rows) ∨ ∃ to since, eff = .restart to since := by
  have hfocus :
    ∀ eff ∈ focusEffects ((s.client? id).any (·.mode == .writable)) s.focused (s.dropClient id),
      eff = .writePty (focusReport false) := by
    intro eff h
    unfold focusEffects at h
    split at h
    · rename_i hc
      simp only [List.mem_singleton] at h
      subst h
      cases hd : (s.dropClient id).focused
      · rfl
      · simp [focused_dropClient s id hd, hd] at hc
    · simp at h
  have hinherit :
    ∀ t : State,
      ∀ eff ∈ (inherit s t id).2,
        (∃ cols rows, eff = .resizePty cols rows) ∨ ∃ to since, eff = .restart to since := by
    intro t eff h
    unfold inherit at h
    split at h
    · split at h
      · unfold resize at h
        dsimp only at h
        split at h
        · simp at h
        · rcases List.mem_cons.mp h with h | h
          · exact .inl ⟨_, _, h⟩
          · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
            exact .inr ⟨_, _, rfl⟩
      · simp at h
    · simp at h
  intro eff h
  simp only [step, closeClient] at h
  split at h
  · simp at h
  · rcases List.mem_append.mp h with h | h
    · simp only [dropConnection] at h
      split at h
      · rcases List.mem_append.mp h with h | h
        · exact .inr (.inl (hfocus eff h))
        · simp only [List.mem_singleton] at h
          exact .inl h
      · exact .inr (.inl (hfocus eff h))
    · exact .inr (.inr (hinherit _ eff h))

theorem checkpointFailed_effects (s : State) :
    (step s .checkpointFailed).2 = showSaves s (s.saves.hear .checkpointFailed) := by rfl

def run (s : State) : List Event → State × List (Effect Plan)
  | [] => (s, [])
  | ev :: evs =>
    let r := step s ev
    let rest := run r.1 evs
    (rest.1, r.2 ++ rest.2)

end Linger.Session
