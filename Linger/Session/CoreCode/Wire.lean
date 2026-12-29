module

public import Linger.Session.CoreSpec

public section

namespace Linger.Session.Wire

def writeU32 (n : UInt32) : List UInt8 :=
  let v := n.toNat
  [UInt8.ofNat (v % 256), UInt8.ofNat (v / 256 % 256), UInt8.ofNat (v / 65536 % 256),
    UInt8.ofNat (v / 16777216 % 256)]

private def readU32 (l : List UInt8) : UInt32 :=
  let b := fun i => (l[i]?.getD 0).toNat
  UInt32.ofNat (b 0 + 256 * (b 1 + 256 * (b 2 + 256 * b 3)))

private def Msg.tag : Msg → UInt8
  | .typed => 0
  | .output _ => 1
  | .resize _ _ => 2
  | .attach _ _ _ => 18
  | .detachAll => 4
  | .kill => 5
  | .info => 6
  | .infoReply _ => 7
  | .history => 8
  | .wait => 10
  | .done => 14
  | .err _ => 15
  | .screen => 16
  | .ended _ => 17
  | .saved _ => 19
  | .upgrade _ => 20
  | .missed _ _ => 24
  | .sized _ _ => 25
  | .saving _ _ => 26
  | .detached => 27
  | .offer _ => 28
  | .unknown t _ => t

private def knownTag (t : UInt8) : Bool :=
  (t ≤ 20 || 24 ≤ t && t ≤ 28) && t != 3 && t != 9 && (t < 11 || 13 < t)

def modeByte : Mode → UInt8
  | .writable => 0
  | .readOnly => 1

def readMode (b : UInt8) : Option Mode :=
  if b = 0 then some .writable else if b = 1 then some .readOnly else none

def outcomeBytes : Outcome → List UInt8
  | .exited code => [0, code]
  | .signaled signal => [1, signal]
  | .unknown => [2, 0]

private def natBytes (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n] else UInt8.ofNat (128 + n % 128) :: natBytes (n / 128)
termination_by n
decreasing_by omega

private def readNatFrom (scale acc : Nat) : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: rest =>
    if b < 128 then some (acc + scale * b.toNat, rest)
    else readNatFrom (128 * scale) (acc + scale * (b.toNat - 128)) rest

private def readNat (l : List UInt8) : Option (Nat × List UInt8) := readNatFrom 1 0 l

private def flagByte (b : Bool) : UInt8 := if b then 1 else 0

private def readFlag (l : List UInt8) : Bool := l.headD 0 != 0

private def Msg.payload : Msg → List UInt8
  | .output b | .infoReply b | .err b | .upgrade b | .offer b => b
  | .resize c r | .sized c r => writeU32 c ++ writeU32 r
  | .attach m c r => modeByte m :: (writeU32 c ++ writeU32 r)
  | .ended o => outcomeBytes o
  | .saved signal => [signal]
  | .missed entered kept => natBytes entered ++ natBytes kept
  | .saving failed late => [flagByte failed, flagByte late]
  | .typed | .detachAll | .kill | .info | .history | .wait | .done | .screen | .detached => []
  | .unknown _ p => p

private def decodeAttach (p : List UInt8) : Msg :=
  match p.head?.bind readMode with
  | some mode => .attach mode (readU32 (p.drop 1)) (readU32 (p.drop 5))
  | none => .unknown 18 p

private def decodeMissed (p : List UInt8) : Msg :=
  match readNat p with
  | some (entered, rest) =>
    match readNat rest with
    | some (kept, []) =>
      if natBytes entered ++ natBytes kept = p then .missed entered kept else .unknown 24 p
    | _ => .unknown 24 p
  | none => .unknown 24 p

private def decodeMsg (tag : UInt8) (p : List UInt8) : Msg :=
  if tag = 0 then if p.isEmpty then .typed else .unknown 0 p
  else
    if tag = 1 then .output p
    else
      if tag = 2 then .resize (readU32 p) (readU32 (p.drop 4))
      else
        if tag = 4 then .detachAll
        else
          if tag = 5 then .kill
          else
            if tag = 6 then .info
            else
              if tag = 7 then .infoReply p
              else
                if tag = 8 then .history
                else
                  if tag = 10 then .wait
                  else
                    if tag = 14 then .done
                    else
                      if tag = 15 then .err p
                      else
                        if tag = 16 then .screen
                        else
                          if tag = 17 then .ended (readOutcome p)
                          else
                            if tag = 18 then decodeAttach p
                            else
                              if tag = 19 then .saved (p.headD 0)
                              else
                                if tag = 20 then .upgrade p
                                else
                                  if tag = 24 then decodeMissed p
                                  else
                                    if tag = 25 then .sized (readU32 p) (readU32 (p.drop 4))
                                    else
                                      if tag = 26 then .saving (readFlag p) (readFlag (p.drop 1))
                                      else
                                        if tag = 27 then .detached
                                        else if tag = 28 then .offer p else .unknown tag p

def Msg.WF (m : Msg) : Prop :=
  m.payload.length ≤ maxPayload ∧
    match m with
    | .unknown t p => knownTag t = false ∨ t = 0 ∧ p ≠ []
    | _ => True

def encode (m : Msg) : List UInt8 := m.tag :: writeU32 (UInt32.ofNat m.payload.length) ++ m.payload

structure Decoder where
  buf : List UInt8 := []
  errored : Bool := false
  deriving Repr, DecidableEq, Inhabited

private def takeFrames (bytes : List UInt8) : List UInt8 × Bool × List Msg :=
  match bytes with
  | t :: l0 :: l1 :: l2 :: l3 :: rest =>
    let len := (readU32 [l0, l1, l2, l3]).toNat
    if len > maxPayload then ([], true, [])
    else
      let payload := rest.take len
      if payload.length < len then (bytes, false, [])
      else
        let (buf, err, msgs) := takeFrames (rest.drop len)
        (buf, err, decodeMsg t payload :: msgs)
  | _ => (bytes, false, [])
termination_by bytes.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

def Decoder.feed (d : Decoder) (chunk : List UInt8) : Decoder × List Msg :=
  if d.errored then (d, [])
  else
    let (buf, err, msgs) := takeFrames (d.buf ++ chunk)
    ({ buf, errored := err }, msgs)

private def decode (bytes : List UInt8) : Decoder × List Msg := Decoder.feed {} bytes

private def Decoder.feedAll (d : Decoder) : List (List UInt8) → Decoder × List Msg
  | [] => (d, [])
  | c :: cs =>
    let r := d.feed c
    let rest := r.1.feedAll cs
    (rest.1, r.2 ++ rest.2)

def inputChunk : Nat := 65536

def inputChunks (bytes : List UInt8) : List (List UInt8) :=
  match bytes with
  | [] => []
  | b :: rest => (b :: rest).take inputChunk :: inputChunks ((b :: rest).drop inputChunk)
termination_by bytes.length
decreasing_by simp only [List.length_drop, List.length_cons, inputChunk]; omega

def admits (level : Option Nat) : Bool := level == some protocol

end Linger.Session.Wire

namespace Linger.Session

@[expose]
def wire : Wire.Codec where
  encode := Wire.encode
  D := Wire.Decoder
  start := {}
  failed := Wire.Decoder.errored
  feed := Wire.Decoder.feed
  admits := Wire.admits

structure Framer where
  decoder : Wire.Decoder := {}
  held : List Wire.Msg := []
  told : Bool := false
  deriving Repr, DecidableEq, Inhabited

def Framer.take (f : Framer) (chunk : List UInt8) : Framer :=
  let fed := wire.feed f.decoder chunk
  { f with
    decoder := fed.1, held := f.held ++ fed.2 }

def Framer.pending (f : Framer) (id : Nat) : List Event :=
  f.held.map (.msg id) ++ if f.decoder.errored && !f.told then [.malformed id] else []

def Framer.holds (f : Framer) : Bool := !f.held.isEmpty || f.decoder.errored && !f.told

def Framer.release (f : Framer) (id : Nat) : Framer × List Event :=
  match f.held with
  | m :: rest => ({ f with held := rest }, [.msg id m])
  | [] =>
    if f.decoder.errored && !f.told then ({ f with told := true }, [.malformed id]) else (f, [])

def Framer.fences (f : Framer) (id : Nat) (reads : List (List UInt8)) : Framer × List Event :=
  let g := f.take (reads.headD [])
  ({ g with held := g.held.dropWhile (· == .info) }, (g.held.takeWhile (· == .info)).map (.msg id))

@[expose]
def framer : Framing where
  F := Framer
  start := {}
  take := Framer.take
  release := Framer.release
  pending := Framer.pending
  holds := Framer.holds
  fences := Framer.fences

end Linger.Session
