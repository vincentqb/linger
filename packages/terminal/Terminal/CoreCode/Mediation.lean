module

public import Terminal.CoreCode.Vt
public import Terminal.CoreSpec.Classes
import Terminal.CoreCode.Render
import Terminal.CoreCode.Cut
import Terminal.CoreSpec.Controls
import all Terminal.CoreCode.Vt

public section

namespace Terminal.Mediation

open Terminal.Vt Terminal.Render

abbrev BEL : UInt8 := 0x07

abbrev STFinal : UInt8 := 0x5C

def da1Reply : Bytes := [ESC, 0x5B, 0x3F, 0x31, 0x3B, 0x32, 0x63]

def versionNumber : String := "0.1.0"

def seen (v : Vt) : Stream.Seen :=
  Stream.seenOf Vt.colCount Vt.rowCount Vt.cursorPos Vt.getModes stick v

def release (verdict : Stream.Verdict) (bytes : Bytes) : Bytes :=
  match verdict with
  | .rewrites bs => bs
  | verdict => if verdict.written then bytes else []

def csiRelease (u : Vt) (verdict : Stream.Verdict) (bytes : Bytes) : Bytes :=
  match verdict with
  | .restates r => r.bytes u.getModes u.getSlots
  | verdict => release verdict bytes

def ctlShown (b : UInt8) : Bytes := release (Stream.controlVerdict b) [b]

def heldPayload (rev : Bytes) : Bytes := (rev.dropWhile (· == ESC)).reverse.drop 2

def keptPayload (rev : Bytes) : Bytes := (heldPayload rev).take (oscCap - 2)

structure ScanStep where
  scan : Scan
  visible : Bytes := []
  replies : Bytes := []
  deriving Repr, DecidableEq

private def Scan.cancel (s : Scan) (b : UInt8) : ScanStep :=
  { scan := .ground,
    visible := s.held ++ [0x18] ++ (if b == 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed }

private def groundStep (b : UInt8) : ScanStep :=
  if b == ESC then { scan := .esc }
  else
    if b < 0x80 then
      { scan := .ground, visible := if 0x20 ≤ b && b < 0x7F then [b] else ctlShown b }
    else
      if 0xC2 ≤ b && b < 0xF5 then { scan := .lead [b] }
      else { scan := .ground, visible := [0xEF, 0xBF, 0xBD] }

private def escStep (b : UInt8) : ScanStep :=
  if b == 0x5B then { scan := .csi [0x5B, ESC] }
  else
    if b == 0x5D then { scan := .osc [0x5D, ESC] false }
    else
      if b == 0x50 then { scan := .dcsHead [0x50, ESC] }
      else
        if b == 0x5F then { scan := .apcIntro }
        else
          if b == 0x58 || b == 0x5E then { scan := .strDrop (b == 0x58) false }
          else
            if b == ESC || b == 0x7F then { scan := .esc }
            else
              if b < 0x20 then { scan := .esc, visible := ctlShown b }
              else
                if b ≤ 0x2F then { scan := .escInter b }
                else
                  if b == 0x5A then { scan := .ground, replies := da1Reply }
                  else { scan := .ground, visible := release (Stream.escVerdict b) [ESC, b] }

private def csiEnd (u v : Vt) (rev : Bytes) (f : UInt8) : ScanStep :=
  if Stream.csiOwned (rev.reverse.drop 2) f then
    { scan := .ground, replies := Stream.csiAnswer versionNumber (seen v) (rev.reverse.drop 2) f }
  else
    { scan := .ground,
      visible := csiRelease u (Stream.csiVerdict (rev.reverse.drop 2) f) (f :: rev).reverse }

def reading (c : CsiState) : Stream.Csi :=
  { marker := if c.priv == 0 then none else some c.priv, params := c.params.toList,
    inters := if c.inter == 0 then [] else [c.inter], ignored := c.ignore }

private def csiLongEnd (u : Vt) (f : UInt8) : ScanStep :=
  match (u.resume f).pstate with
  | .csi s =>
    let c := s.close
    if c.inter == 0xFF || (reading c).asks f || (reading c).modeAsked f then { scan := .ground }
    else { scan := .ground, visible := csiRelease u (Stream.longVerdict (reading c) f) [] }
  | _ => { scan := .ground }

private def oscEnd (p t : Bytes) : ScanStep :=
  if Stream.oscQuery p || Stream.oscAsks p then { scan := .ground, replies := Stream.oscReply p }
  else
    let q := if Stream.oscNumber p = some 0 ∨ Stream.oscNumber p = some 2 then Cut.kept p else p
    { scan := .ground,
      visible := release (Stream.oscVerdict q) ([ESC, 0x5D] ++ shownPayload q ++ t) }

private def dcsHeadEnd (rev : Bytes) (f : UInt8) : ScanStep :=
  let head := rev.reverse.drop 2
  if f == 0x71 && (head == [0x2B] || head == [0x24]) then { scan := .dcs (head.headD 0) [] false }
  else
    if f == 0x51 && head == [0x2B] then { scan := .strDrop false false }
    else
      if (Stream.strVerdict 0x50 (head ++ [f])).written then
        { scan := .strPass false false, visible := (f :: rev).reverse }
      else { scan := .strDrop false false }

private def vs16Dropped (u : Vt) : Bool :=
  Stream.dropsVs16 Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.getModes { u with u8need := 0 }

private def Scan.stepLow (s : Scan) (u v : Vt) (b : UInt8) : ScanStep :=
  match s with
  | .ground => groundStep b
  | .lead rev =>
    if u.u8need == 0 || !u.fits b then
      let g := groundStep b
      { g with visible := [0xEF, 0xBF, 0xBD] ++ g.visible }
    else
      if u.u8need == 1 then
        { scan := .ground,
          visible :=
            if u.prints b && !((b :: rev).reverse == Vt.Ref.utf8 [0xFE0F] && vs16Dropped u) then
              (b :: rev).reverse
            else [] }
      else
        if rev.length < 3 then { scan := .lead (b :: rev) }
        else { scan := .ground, visible := (b :: rev).reverse }
  | .esc => escStep b
  | .escInter first =>
    if 0x30 ≤ b && b ≤ 0x7E then
      { scan := .ground, visible := release (Stream.escSeqVerdict [first] b) [ESC, first, b] }
    else
      if 0x20 ≤ b && b ≤ 0x2F then { scan := .escDrop }
      else
        if b == ESC then { scan := .esc }
        else if b == 0x7F then { scan := s } else { scan := s, visible := ctlShown b }
  | .escDrop =>
    if 0x30 ≤ b && b ≤ 0x7E then { scan := .ground }
    else
      if b == ESC then { scan := .esc }
      else if b < 0x20 then { scan := s, visible := ctlShown b } else { scan := s }
  | .csi rev =>
    if 0x40 ≤ b && b ≤ 0x7E then csiEnd u v rev b
    else
      if b == ESC then { scan := .esc }
      else
        if b < 0x20 then { scan := s, visible := ctlShown b }
        else
          if b == 0x7F then { scan := s }
          else if rev.length < csiCap then { scan := .csi (b :: rev) } else { scan := .csiLong }
  | .csiLong =>
    if 0x40 ≤ b && b ≤ 0x7E then csiLongEnd u b
    else
      if b == ESC then { scan := .esc }
      else if b < 0x20 then { scan := s, visible := ctlShown b } else { scan := s }
  | .osc rev escSeen =>
    if escSeen then
      if b == STFinal || b == BEL then oscEnd (heldPayload rev) [ESC, STFinal]
      else
        if b == ESC || b == 0x7F then { scan := s }
        else
          if b < 0x20 then { scan := s, visible := ctlShown b }
          else
            let e := escStep b
            { e with visible := rev.reverse.dropLast ++ [0x18] ++ e.visible }
    else
      if b == BEL then oscEnd (rev.reverse.drop 2) [BEL]
      else
        if rev.length < oscCap then { scan := .osc (b :: rev) (b == ESC) }
        else
          match Stream.oscKind (rev.reverse.drop 2) with
          | some kind => { scan := .oscHeld kind (b :: rev) (rev.length + 1) (b == ESC) }
          | none => { scan := .oscDrop (b == ESC) }
  | .oscHeld kind rev count escSeen =>
    if escSeen then
      if b == STFinal || b == BEL then oscEnd (heldPayload rev) [ESC, STFinal]
      else
        if b == ESC || b == 0x7F then { scan := s }
        else if b < 0x20 then { scan := s, visible := ctlShown b } else escStep b
    else
      if b == BEL then oscEnd (rev.reverse.drop 2) [BEL]
      else
        if count < holdCap then
          if kind == .title && Vt.oscKept + 2 ≤ count then
            if b == ESC then { scan := .oscHeld kind (b :: rev) (count + 1) true }
            else { scan := s }
          else { scan := .oscHeld kind (b :: rev) (count + 1) (b == ESC) }
        else
          if kind == .data then
            if b == ESC then { scan := .oscPass true, visible := rev.reverse }
            else { scan := .oscPass false, visible := (b :: rev).reverse }
          else { scan := .oscDrop (b == ESC) }
  | .oscPass escSeen =>
    if escSeen then
      if b == STFinal || b == BEL then { scan := .ground, visible := [ESC, STFinal] }
      else
        if b == ESC || b == 0x7F then { scan := s }
        else
          if b < 0x20 then { scan := .oscDrop true, visible := 0x18 :: ctlShown b }
          else
            let e := escStep b
            { e with visible := 0x18 :: e.visible }
    else
      if b == BEL then { scan := .ground, visible := [BEL] }
      else if b == ESC then { scan := .oscPass true } else { scan := s, visible := [b] }
  | .oscDrop escSeen =>
    if escSeen then
      if b == STFinal || b == BEL then { scan := .ground }
      else
        if b == ESC || b == 0x7F then { scan := s }
        else if b < 0x20 then { scan := s, visible := ctlShown b } else escStep b
    else
      if b == BEL then { scan := .ground }
      else if b == ESC then { scan := .oscDrop true } else { scan := s }
  | .dcsHead rev =>
    if 0x40 ≤ b && b ≤ 0x7E then dcsHeadEnd rev b
    else
      if 0x20 ≤ b && b ≤ 0x3F then
        if rev.length < csiCap then { scan := .dcsHead (b :: rev) }
        else { scan := .strDrop false false }
      else
        if b == ESC then { scan := .strDrop false true }
        else if b == BEL then { scan := s, visible := [BEL] } else { scan := .strDrop false false }
  | .dcs kind payloadRev escSeen =>
    if escSeen then
      if b == STFinal then { scan := .ground, replies := Stream.dcsReply kind payloadRev.reverse }
      else
        if b == ESC || b == 0x7F then { scan := s }
        else
          if b < 0x20 then { scan := s, visible := ctlShown b }
          else
            let e := escStep b
            { e with visible := (Scan.dcs kind payloadRev false).held ++ [0x18] ++ e.visible }
    else
      if b == ESC then
        if payloadRev.length + 5 ≤ dcsCap then { scan := .dcs kind payloadRev true }
        else { scan := .strDrop false true }
      else
        if b == BEL then { scan := s, visible := [BEL] }
        else
          if payloadRev.length + 5 ≤ dcsCap then { scan := .dcs kind (b :: payloadRev) false }
          else { scan := .strDrop false false }
  | .apcIntro =>
    if b == 0x47 then { scan := .strPass false false, visible := [ESC, 0x5F, 0x47] }
    else
      if b == ESC then { scan := .strDrop false true }
      else
        if b == BEL then { scan := .strDrop false false, visible := [BEL] }
        else { scan := .strDrop false false }
  | .strPass escSeen rang =>
    if escSeen then
      if b == STFinal then { scan := .ground, visible := [ESC, STFinal] ++ s.owed }
      else
        if b == BEL then { scan := .strPass true true }
        else
          if b == ESC || b == 0x7F then { scan := s }
          else
            if b < 0x20 then
              { scan := .strDrop false true, visible := [0x18] ++ s.owed ++ ctlShown b }
            else
              let e := escStep b
              { e with visible := [0x18] ++ s.owed ++ e.visible }
    else
      if b == ESC then { scan := .strPass true rang }
      else if b == BEL then { scan := .strPass false true } else { scan := s, visible := [b] }
  | .strDrop sos escSeen =>
    if escSeen then
      if b == STFinal then { scan := .ground }
      else
        if b == ESC || b == 0x7F then { scan := s }
        else if b < 0x20 then { scan := s, visible := ctlShown b } else escStep b
    else
      if b == ESC then { scan := .strDrop sos true }
      else if b == BEL && !sos then { scan := s, visible := [BEL] } else { scan := s }
  | .c1 inner => { scan := inner }

private def Scan.folds : Scan → Bool
  | .esc | .escInter _ | .escDrop | .csi _ | .csiLong => true
  | .osc _ escSeen | .oscHeld _ _ _ escSeen | .oscPass escSeen | .oscDrop escSeen |
    .dcs _ _ escSeen | .strPass escSeen _ | .strDrop _ escSeen => escSeen
  | _ => false

private def Scan.step (s : Scan) (u v : Vt) (b : UInt8) : ScanStep :=
  if b == 0x18 || b == 0x1A then s.cancel b
  else
    match s with
    | .c1 inner =>
      if 0x21 ≤ b && b ≤ 0x7F then inner.stepLow u v b
      else
        let g := groundStep b
        { g with
          visible :=
            inner.held ++ (if inner.inside then [0x18] else []) ++ inner.owed ++ g.visible }
    | s =>
      if s.folds then
        if 0x80 ≤ fold b then
          if b < 0xA0 then { scan := .c1 s }
          else { scan := .ground, visible := s.held ++ (if s.inside then [0x18] else []) ++ s.owed }
        else s.stepLow u v (fold b)
      else s.stepLow u v b

private def Scan.resumed (s : Scan) (b : UInt8) : Scan :=
  match s with
  | .c1 inner => if 0x21 ≤ b && b ≤ 0x7F then inner else .ground
  | s => s

def repOut (u : Vt) (k : Nat) : Bytes :=
  match u.last with
  | some ch =>
    (Stream.repRuns Vt.feed Vt.colCount Vt.cursorPos Vt.getModes { u with pstate := .ground }
          (some ch) k).flatMap
      fun m =>
      utf8s [textChar ch] ++
        if Ref.regional ch = true then
          (if 2 ≤ m then utf8s [textChar ch] else []) ++ if 3 ≤ m then csiNum (m - 2) 0x62 else []
        else if 2 ≤ m then csiNum (m - 1) 0x62 else []
  | none => []

def repRelease (u : Vt) (b : UInt8) : Option Bytes :=
  match (u.resume b).pstate with
  | .csi s =>
    if fold b == 0x62 && s.inter == 0 && !s.close.ignore && s.close.takes 0x62 then
      some (repOut u (min (s.close.arg 0 1) (u.cols * u.rows)))
    else none
  | _ => none

private def Scan.advance (s : Scan) (u v : Vt) (b : UInt8) : ScanStep :=
  match s.resumed b, repRelease u b with
  | .csi _, some out | .csiLong, some out => { scan := .ground, visible := out }
  | _, _ => s.step u v b

def Scan.atEnd : Scan → Bytes
  | .lead _ => []
  | s => s.held

def finish (s : Scan) : Bytes × Scan := (s.atEnd, .ground)

structure Heard where
  asks : Bool := false
  notice : Option Bytes := none
  progress : Option (Option Progress) := none
  deriving Repr, DecidableEq

def heardOsc (payload : Bytes) : Heard :=
  { asks := (noticeOf payload).isSome, notice := noticeOf payload, progress := progressOf payload }

def Scan.hears (s : Scan) (b : UInt8) : Heard :=
  if b == 0x18 || b == 0x1A then {}
  else
    match s with
    | .ground | .lead _ | .esc | .escInter _ | .escDrop | .csi _ | .csiLong | .dcsHead _ | .dcs .. |
      .apcIntro | .strPass .. => { asks := b == BEL }
    | .strDrop sos escSeen => { asks := b == BEL && (escSeen || !sos) }
    | .c1 inner => if 0x21 ≤ b && b ≤ 0x7F then inner.hears b else { asks := b == BEL }
    | .osc rev escSeen =>
      if escSeen then if fold b == BEL || fold b == STFinal then heardOsc (heldPayload rev) else {}
      else if b == BEL then heardOsc (heldPayload rev) else {}
    | .oscHeld _ rev _ escSeen =>
      if escSeen then if fold b == BEL || fold b == STFinal then heardOsc (keptPayload rev) else {}
      else if b == BEL then heardOsc (keptPayload rev) else {}
    | .oscPass _ | .oscDrop _ => {}

def Scan.mark (s : Scan) (b : UInt8) : Option Mark :=
  if b == 0x18 || b == 0x1A then none
  else
    match s with
    | .osc rev escSeen =>
      if escSeen then
        if fold b == BEL || fold b == STFinal then markOf (heldPayload rev) true else none
      else if b == BEL then markOf (heldPayload rev) true else none
    | .oscHeld _ rev _ escSeen =>
      if escSeen then
        if fold b == BEL || fold b == STFinal then markOf (keptPayload rev) false else none
      else if b == BEL then markOf (keptPayload rev) false else none
    | .c1 inner => if 0x21 ≤ b && b ≤ 0x7F then inner.mark b else none
    | _ => none

def passedClip (u : Vt) : Option (Option Clip) :=
  match u.pstate with
  | .osc acc _ => if clipBegins (acc.toList.take (oscCap - 2)) then some none else none
  | _ => none

def Scan.clip (s : Scan) (u : Vt) (b : UInt8) : Option (Option Clip) :=
  if b == 0x18 || b == 0x1A then none
  else
    match s with
    | .osc rev escSeen =>
      if escSeen then
        if fold b == BEL || fold b == STFinal then clipOf (heldPayload rev) (rev.length + 1)
        else none
      else if b == BEL then clipOf (heldPayload rev) (rev.length + 1) else none
    | .oscHeld _ rev count escSeen =>
      if escSeen then
        if fold b == BEL || fold b == STFinal then clipOf (heldPayload rev) (count + 1) else none
      else if b == BEL then clipOf (heldPayload rev) (count + 1) else none
    | .oscPass escSeen =>
      if escSeen then if fold b == BEL || fold b == STFinal then passedClip u else none
      else if b == BEL then passedClip u else none
    | .c1 inner => if 0x21 ≤ b && b ≤ 0x7F then inner.clip (u.resume b) b else none
    | _ => none

def addedLines (before after : Vt) : Bool :=
  before.sb.data.size < after.sb.data.size ||
    (before.sb.data.size == after.sb.data.size && before.sb.start != after.sb.start)

def feed (v : Vt) (scan : Scan) : Bytes → Result Vt
  | [] => { vt := v, scan, visible := [], replies := [] }
  | b :: bs =>
      let v' := v.step b
      let out := scan.advance v v' b
      let heard := scan.hears b
      let rest := feed v' out.scan bs
      { vt := rest.vt, scan := rest.scan, visible := out.visible ++ rest.visible,
        replies := out.replies ++ rest.replies, asks := heard.asks || rest.asks,
        notice := rest.notice.or heard.notice, marks := (scan.mark b).toList ++ rest.marks,
        progress := rest.progress.or heard.progress, lines := addedLines v v' || rest.lines,
        clips := (scan.clip v b).toList ++ rest.clips }

private def Scan.lowReads (s : Scan) (b : UInt8) : Bool :=
  match s with
  | .csi rev => Stream.csiOwned (rev.reverse.drop 2) b
  | _ => false

private def Scan.readsAfter (s : Scan) (b : UInt8) : Bool :=
  match s with
  | .c1 inner => inner.lowReads b
  | s => s.lowReads (fold b)

private theorem Scan.stepLow_after (s : Scan) (u v w : Vt) (b : UInt8) (h : s.lowReads b = false) :
    s.stepLow u v b = s.stepLow u w b := by
  cases s
  case csi rev =>
    simp only [Scan.lowReads] at h
    simp only [Scan.stepLow, csiEnd, h, Bool.false_eq_true, ↓reduceIte]
  all_goals rfl

private theorem Scan.advance_after (s : Scan) (u v w : Vt) (b : UInt8)
    (h : s.readsAfter b = false) : s.advance u v b = s.advance u w b := by
  have hstep : s.step u v b = s.step u w b := by
    cases s
    case c1 inner =>
      simp only [Scan.readsAfter] at h
      simp only [Scan.step, Scan.stepLow_after inner u v w b h]
    case csi rev =>
      simp only [Scan.readsAfter] at h
      simp only [Scan.step, Scan.folds, ↓reduceIte, Scan.stepLow_after (.csi rev) u v w (fold b) h]
    all_goals rfl
  simp only [Scan.advance, hstep]

private structure Gathered where
  visible : Bytes := []
  replies : Bytes := []
  asks : Bool := false
  notice : Option Bytes := none
  marks : List Mark := []
  progress : Option (Option Progress) := none
  lines : Bool := false
  clips : List (Option Clip) := []

private def Gathered.add (g : Gathered) (out : ScanStep) (heard : Heard) (mark : Option Mark)
    (clip : Option (Option Clip)) (lines : Bool) : Gathered :=
  { visible := out.visible.reverseAux g.visible, replies := out.replies.reverseAux g.replies,
    asks := g.asks || heard.asks, notice := heard.notice.or g.notice,
    marks := mark.toList.reverseAux g.marks, progress := heard.progress.or g.progress,
    lines := g.lines || lines, clips := clip.toList.reverseAux g.clips }

private def addedSince (size start : Nat) (after : Vt) : Bool :=
  size < after.sb.data.size || (size == after.sb.data.size && start != after.sb.start)

private def Scan.plainRun (s : Scan) (v : Vt) (bs : Bytes) : Nat :=
  match s with
  | .ground => v.plainRun bs
  | _ => 0

private def feedOnto (v : Vt) (scan : Scan) (g : Gathered) : Bytes → Result Vt
  | [] =>
    { vt := v, scan, visible := g.visible.reverse, replies := g.replies.reverse, asks := g.asks,
      notice := g.notice, marks := g.marks.reverse, progress := g.progress, lines := g.lines,
      clips := g.clips.reverse }
  | b :: bs =>
    let k := scan.plainRun v (b :: bs)
    if _ : k ≠ 0 then
      feedOnto (v.layPlain (b :: bs) k) scan
        { g with visible := ((b :: bs).take k).reverseAux g.visible } ((b :: bs).drop k)
    else
      let heard := scan.hears b
      let mark := scan.mark b
      let clip := scan.clip v b
      let size := v.sb.data.size
      let start := v.sb.start
      if scan.readsAfter b then
        let v' := v.step b
        let out := scan.advance v v' b
        feedOnto v' out.scan (g.add out heard mark clip (addedSince size start v')) bs
      else
        let out := scan.advance v v b
        let v' := v.step b
        feedOnto v' out.scan (g.add out heard mark clip (addedSince size start v')) bs
termination_by bs => bs.length
decreasing_by
  · simp only [List.length_drop, List.length_cons]; omega
  · simp
  · simp

private theorem feed_plain (v : Vt) (b : UInt8) (bs : List UInt8) (hb : plain b = true)
    (hsb : (v.step b).sb = v.sb) :
    feed v .ground (b :: bs) =
      { feed (v.step b) .ground bs with visible := b :: (feed (v.step b) .ground bs).visible } := by
  have hn : 0x20 ≤ b.toNat ∧ b.toNat < 0x7F := by
    simpa [plain, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] using hb
  have ne (c : UInt8) (hc : c.toNat < 0x20) : (b == c) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← UInt8.toNat_inj]; omega
  have hlow : b < 0x80 := by
    rw [UInt8.lt_iff_toNat_lt]; exact Nat.lt_trans hn.2 (by decide)
  have hadvance : Scan.advance .ground v (v.step b) b = { scan := .ground, visible := [b] } := by
    show Scan.step .ground v (v.step b) b = _
    unfold Scan.step
    rw [ite_eq_right (by simp [ne 0x18 (by decide), ne 0x1A (by decide)])]
    show groundStep b = _
    unfold groundStep
    unfold plain at hb
    rw [ite_eq_right (by simp [ne ESC (by decide)]), ite_eq_left hlow, ite_eq_left hb]
  have hlines : addedLines v (v.step b) = false := by simp [addedLines, hsb]
  have hhears : Scan.hears .ground b = {} := by
    unfold Scan.hears
    rw [ite_eq_right (by simp [ne 0x18 (by decide), ne 0x1A (by decide)])]
    simp [ne BEL (by decide)]
  have hmark : Scan.mark .ground b = none := by
    unfold Scan.mark; split <;> rfl
  have hclip : Scan.clip .ground v b = none := by
    unfold Scan.clip; split <;> rfl
  simp [feed, hadvance, hlines, hhears, hmark, hclip]

private theorem feed_run (k : Nat) :
    ∀ (v : Vt) (bs : List UInt8),
      v.RunsPlain →
        k + 1 ≤ v.line.plainRun v.cursor.x (v.cols - 1 - v.cursor.x) bs →
        feed v .ground bs =
          { feed (v.layPlain bs (k + 1)) .ground (bs.drop (k + 1)) with
            visible :=
              bs.take (k + 1) ++ (feed (v.layPlain bs (k + 1)) .ground (bs.drop (k + 1))).visible
            } := by
  induction k with
  | zero =>
    intro v bs h hk
    obtain ⟨b, rest, rfl, hb, hstep, -, -⟩ := h.step hk
    rw [feed_plain v b rest hb
        (by
          rw [hstep]; rfl),
      hstep]
    rfl
  | succ k ih =>
    intro v bs h hk
    obtain ⟨b, rest, rfl, hb, hstep, htail, hrest⟩ := h.step hk
    rw [feed_plain v b rest hb
        (by
          rw [hstep]; rfl),
      ih _ _ htail hrest, hstep, v.layPlain_succ]
    rfl

private theorem feedOnto_eq (v : Vt) (scan : Scan) (g : Gathered) (bs : Bytes) :
    feedOnto v scan g bs =
      { feed v scan bs with
        visible := g.visible.reverse ++ (feed v scan bs).visible,
        replies := g.replies.reverse ++ (feed v scan bs).replies,
        asks := g.asks || (feed v scan bs).asks, notice := (feed v scan bs).notice.or g.notice,
        marks := g.marks.reverse ++ (feed v scan bs).marks,
        progress := (feed v scan bs).progress.or g.progress,
        lines := g.lines || (feed v scan bs).lines,
        clips := g.clips.reverse ++ (feed v scan bs).clips } := by
  fun_induction feedOnto v scan g bs with
  | case1 v scan g => simp [feed]
  | case2 v scan g b bs k hk ih =>
    rw [ih]
    cases scan with
    | ground =>
      obtain ⟨hv, hrun⟩ := v.plainRun_spec (b :: bs) hk
      have :=
        feed_run (k - 1) v (b :: bs) hv
          (by
            rw [← hrun]; show k - 1 + 1 ≤ k; omega)
      rw [show k - 1 + 1 = k by omega] at this
      rw [this]
      simp [List.reverseAux_eq]
    | _ => exact absurd rfl hk
  | case3 v scan g b bs k hk heard mark clip size start hr v' out
    ih =>
    rw [ih]
    simp [feed, Gathered.add, addedSince, addedLines, List.reverseAux_eq, Bool.or_assoc,
      Option.or_assoc, heard, mark, clip, size, start, v', out]
  | case4 v scan g b bs k hk heard mark clip size start hr out v'
    ih =>
    rw [ih]
    have hout : out = scan.advance v (v.step b) b :=
      Scan.advance_after scan v v (v.step b) b (by simpa using hr)
    simp [feed, Gathered.add, addedSince, addedLines, List.reverseAux_eq, Bool.or_assoc,
      Option.or_assoc, heard, mark, clip, size, start, v', hout]

def feedLinear (v : Vt) (scan : Scan) (bytes : Bytes) : Result Vt := feedOnto v scan {} bytes

@[csimp]
theorem feed_eq_feedLinear : @feed = @feedLinear := by
  funext v scan bytes
  simp [feedLinear, feedOnto_eq]

end Terminal.Mediation
