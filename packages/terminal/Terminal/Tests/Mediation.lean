module

import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Mediation
import Terminal.CoreCode.Render
meta import Terminal.CoreCode.Mediation
meta import Terminal.CoreCode.Render

namespace Terminal.Mediation.Tests

open Terminal.Vt Terminal.Render

structure OwnedCase where
  request : Bytes
  reply : Bytes

def profileVt : Vt :=
  { Vt.init 80 24 with
    cursor := { x := 6, y := 8 }, top := 3, bot := 20, modes := { origin := true } }

def csiAnswer (v : Vt) (request : Bytes) : Bytes := Stream.csiReply versionNumber (seen v) request

def owns (v : Vt) (request : Bytes) : OwnedCase := ⟨request, csiAnswer v request⟩

def ownedCases (v : Vt) : List OwnedCase :=
  [⟨[ESC, 0x5B, 0x63], da1Reply⟩, ⟨[ESC, 0x5B, 0x30, 0x63], da1Reply⟩, ⟨[ESC, 0x5A], da1Reply⟩,
    owns v [ESC, 0x5B, 0x3E, 0x63], owns v [ESC, 0x5B, 0x3E, 0x30, 0x63],
    owns v [ESC, 0x5B, 0x35, 0x6E], owns v [ESC, 0x5B, 0x3F, 0x35, 0x6E],
    owns v [ESC, 0x5B, 0x36, 0x6E], owns v [ESC, 0x5B, 0x3F, 0x36, 0x6E],
    owns v [ESC, 0x5B, 0x3E, 0x71], owns v [ESC, 0x5B, 0x3E, 0x30, 0x71],
    owns v [ESC, 0x5B, 0x31, 0x38, 0x74],
    ⟨[ESC, 0x5D, 0x31, 0x30, 0x3B, 0x3F, BEL], Stream.oscReply [0x31, 0x30, 0x3B, 0x3F]⟩,
    ⟨[ESC, 0x5D, 0x31, 0x30, 0x3B, 0x3F, ESC, STFinal], Stream.oscReply [0x31, 0x30, 0x3B, 0x3F]⟩,
    ⟨[ESC, 0x5D, 0x31, 0x31, 0x3B, 0x3F, BEL], Stream.oscReply [0x31, 0x31, 0x3B, 0x3F]⟩,
    ⟨[ESC, 0x5D, 0x31, 0x31, 0x3B, 0x3F, ESC, STFinal], Stream.oscReply [0x31, 0x31, 0x3B, 0x3F]⟩,
    ⟨[ESC, 0x5D, 0x31, 0x32, 0x3B, 0x3F, BEL], Stream.oscReply [0x31, 0x32, 0x3B, 0x3F]⟩,
    ⟨[ESC, 0x5D, 0x31, 0x32, 0x3B, 0x3F, ESC, STFinal], Stream.oscReply [0x31, 0x32, 0x3B, 0x3F]⟩,
    ⟨[ESC, 0x50, 0x2B, 0x71, 0x54, 0x4E, ESC, STFinal], Stream.dcsReply 0x2B [0x54, 0x4E]⟩,
    ⟨[ESC, 0x50, 0x24, 0x71, 0x6D, ESC, STFinal], Stream.dcsReply 0x24 [0x6D]⟩,
    ⟨[ESC, 0x5B, 0x3F, 0x75], []⟩, ⟨[ESC, 0x5B, 0x32, 0x30, 0x74], []⟩,
    ⟨[ESC, 0x5B, 0x32, 0x31, 0x74], []⟩,
    ⟨[ESC, 0x5D, 0x35, 0x32, 0x3B, 0x63, 0x3B, 0x3F, ESC, STFinal], []⟩,
    ⟨[ESC, 0x5D, 0x35, 0x32, 0x3B, 0x3B, 0x3F, BEL], []⟩,
    ⟨[ESC, 0x5D, 0x35, 0x32, 0x3B, 0x70, 0x63, 0x3B, 0x3F, BEL], []⟩,
    ⟨[ESC, 0x5D, 0x34, 0x3B, 0x31, 0x3B, 0x3F, BEL], []⟩,
    ⟨[ESC, 0x5D, 0x34, 0x3B, 0x32, 0x35, 0x35, 0x3B, 0x3F, ESC, STFinal], []⟩,
    ⟨[ESC, 0x5D, 0x35, 0x3B, 0x30, 0x3B, 0x3F, BEL], []⟩,
    ⟨[ESC, 0x5D, 0x31, 0x33, 0x3B, 0x3F, BEL], []⟩,
    ⟨[ESC, 0x5D, 0x31, 0x39, 0x3B, 0x3F, ESC, STFinal], []⟩, ⟨[ESC, 0x5B, 0x3D, 0x63], []⟩,
    ⟨[ESC, 0x5B, 0x3F, 0x39, 0x39, 0x36, 0x6E], []⟩, ⟨[ESC, 0x5B, 0x3F, 0x34, 0x6D], []⟩,
    ⟨[ESC, 0x5B, 0x31, 0x39, 0x74], []⟩, ⟨[ESC, 0x5B, 0x78], []⟩,
    ⟨[ESC, 0x5D, 0x36, 0x30, BEL], []⟩]

example : da1Reply = [ESC, 0x5B, 0x3F, 0x31, 0x3B, 0x32, 0x63] := by native_decide

example :
    csiAnswer profileVt [ESC, 0x5B, 0x3E, 0x63] =
        [ESC, 0x5B, 0x3E, 0x30, 0x3B, 0x30, 0x3B, 0x30, 0x63] ∧
      csiAnswer profileVt [ESC, 0x5B, 0x35, 0x6E] = [ESC, 0x5B, 0x30, 0x6E] ∧
      csiAnswer profileVt [ESC, 0x5B, 0x3F, 0x35, 0x6E] = [ESC, 0x5B, 0x3F, 0x30, 0x6E] := by
  native_decide

example : csiAnswer profileVt [ESC, 0x5B, 0x36, 0x6E] = [ESC, 0x5B, 0x36, 0x3B, 0x37, 0x52] := by
  native_decide

example :
    csiAnswer profileVt [ESC, 0x5B, 0x3F, 0x36, 0x6E] =
      [ESC, 0x5B, 0x3F, 0x36, 0x3B, 0x37, 0x52] := by
  native_decide

example :
    csiAnswer profileVt [ESC, 0x5B, 0x3E, 0x71] =
      [ESC, 0x50, 0x3E, 0x7C] ++ ("linger " ++ versionNumber).toUTF8.toList ++ [ESC, STFinal] := by
  native_decide

example :
    csiAnswer profileVt [ESC, 0x5B, 0x31, 0x38, 0x74] =
      [ESC, 0x5B, 0x38, 0x3B, 0x32, 0x34, 0x3B, 0x38, 0x30, 0x74] := by
  native_decide

example :
    Stream.oscReply [0x31, 0x31, 0x3B, 0x3F] =
        [ESC, 0x5D, 0x31, 0x31, 0x3B] ++ "rgb:0000/0000/0000".toUTF8.toList ++ [ESC, STFinal] ∧
      Stream.dcsReply 0x24 [0x6D] = [ESC, 0x50, 0x30, 0x24, 0x72, ESC, STFinal] := by
  native_decide

def ownedAtSplit (v : Vt) (c : OwnedCase) (i : Nat) : Bool :=
  let a := feed v .ground (c.request.take i)
  let b := feed a.vt a.scan (c.request.drop i)
  a.visible ++ b.visible == [] && a.replies ++ b.replies == c.reply && b.scan == .ground

def ownedAllSplits (v : Vt) (c : OwnedCase) : Bool :=
  (List.range (c.request.length + 1)).all (ownedAtSplit v c)

example : (ownedCases profileVt).length = 37 := by native_decide

example : (ownedCases profileVt).all (ownedAllSplits profileVt) = true := by native_decide

example :
    ownedAllSplits profileVt ⟨[ESC, 0x5A], [ESC, 0x5B, 0x3F, 0x31, 0x3B, 0x32, 0x63]⟩ = true := by
  native_decide

def finishAtPrefix (v : Vt) (c : OwnedCase) (i : Nat) : Bool :=
  let pref := c.request.take i
  let r := feed v .ground pref
  let flushed := finish r.scan
  r.visible ++ flushed.1 == pref && r.replies == [] && flushed.2 == .ground

def finishAllProperPrefixes (v : Vt) (c : OwnedCase) : Bool :=
  (List.range c.request.length).all (finishAtPrefix v c)

example : (ownedCases profileVt).all (finishAllProperPrefixes profileVt) = true := by native_decide

def seenAtSplit (v : Vt) (seq : Bytes) (i : Nat) : Bytes × Bytes × Scan :=
  let a := feed v .ground (seq.take i)
  let b := feed a.vt a.scan (seq.drop i)
  (a.visible ++ b.visible, a.replies ++ b.replies, b.scan)

def seenAllSplits (v : Vt) (seq : Bytes) (expected : Bytes × Bytes × Scan) : Bool :=
  (List.range (seq.length + 1)).all fun i => seenAtSplit v seq i == expected

def passthroughAllSplits (v : Vt) (seq : Bytes) : Bool := seenAllSplits v seq (seq, [], .ground)

def withheldAllSplits (v : Vt) (seq : Bytes) : Bool := seenAllSplits v seq ([], [], .ground)

def passthroughWhole (v : Vt) (seq : Bytes) : Bool :=
  let r := feed v .ground seq
  r.visible == seq && r.replies == [] && r.scan == .ground

def withheldWhole (v : Vt) (seq : Bytes) : Bool :=
  let r := feed v .ground seq
  r.visible == [] && r.replies == [] && r.scan == .ground

def osc (payload : String) (st : Bool) : Bytes :=
  [ESC, 0x5D] ++ payload.toUTF8.toList ++ (if st then [ESC, STFinal] else [BEL])

def csiOf (body : String) : Bytes := [ESC, 0x5B] ++ body.toUTF8.toList

example :
    passthroughAllSplits profileVt (csiOf "A") = true ∧
      passthroughAllSplits profileVt (osc "2;x" false) = true ∧
      passthroughAllSplits profileVt (csiOf "2J") = true ∧
      passthroughAllSplits profileVt (osc "7;file://h/x" false) = true ∧
      passthroughAllSplits profileVt (csiOf "?1h") = true ∧
      passthroughAllSplits profileVt (csiOf "5m") = true := by
  native_decide

def clipboardSet : Bytes :=
  [ESC, 0x5D, 0x35, 0x32, 0x3B, 0x63, 0x3B, 0x61, 0x47, 0x6B, 0x3D, ESC, STFinal]

example : passthroughAllSplits profileVt clipboardSet = true := by native_decide

example : passthroughAllSplits profileVt (osc "4;1;rgb:f/0/0" false) = true := by native_decide

def unownedLookalikes : List Bytes :=
  [osc "52;c;?x" false, osc "4;1;?;2;?" false, osc "4;;?" false, csiOf "22;0t"]

example : unownedLookalikes.all (withheldAllSplits profileVt) = true := by native_decide

example :
    withheldAllSplits profileVt (csiOf "99z") = true ∧
      withheldAllSplits profileVt (osc "1234;x" false) = true := by
  native_decide

example :
    withheldAllSplits profileVt (csiOf "i") = true ∧
      withheldAllSplits profileVt (csiOf "0i") = true ∧
      withheldAllSplits profileVt (csiOf "4i") = true ∧
      withheldAllSplits profileVt (csiOf "5i") = true := by
  native_decide

example :
    withheldAllSplits profileVt (csiOf ">4;1m") = true ∧
      withheldAllSplits profileVt (csiOf ">4;2m") = true ∧
      withheldAllSplits profileVt (csiOf ">1u") = true ∧
      withheldAllSplits profileVt (csiOf "=1;1u") = true ∧
      withheldAllSplits profileVt (csiOf "<u") = true ∧
      withheldAllSplits profileVt (csiOf ">4n") = true := by
  native_decide

example :
    withheldAllSplits profileVt [ESC, 0x5B, 0xBE, 0x34, 0x3B, 0x32, 0x6D] = true ∧
      withheldAllSplits profileVt [ESC, 0xDB, 0x3E, 0x34, 0x3B, 0x32, 0x6D] = true := by
  native_decide

example :
    seenAllSplits profileVt [0xC2, 0x9B, 0x3E, 0x34, 0x3B, 0x32, 0x6D]
        ([0x3E, 0x34, 0x3B, 0x32, 0x6D], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [0x61, 0x05, 0x62] ([0x61, 0x62], [], .ground) = true ∧
      seenAllSplits profileVt [0x61, 0x7F, 0x62] ([0x61, 0x62], [], .ground) = true := by
  native_decide

example :
    withheldAllSplits profileVt (csiOf "4J") = true ∧
      withheldAllSplits profileVt (csiOf "3K") = true ∧
      withheldAllSplits profileVt (csiOf "?4J") = true ∧
      withheldAllSplits profileVt (csiOf "?3K") = true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5E, 0x61, BEL, 0x62, ESC, STFinal] ([BEL], [], .ground) = true ∧
      withheldAllSplits profileVt [ESC, 0x58, 0x61, BEL, 0x62, ESC, STFinal] = true := by
  native_decide

example :
    withheldAllSplits profileVt
        ([ESC, 0x50, 0x2B, 0x51] ++ "616c6c6f77".toUTF8.toList ++ [ESC, STFinal]) =
      true := by
  native_decide

example :
    withheldWhole profileVt
        ([ESC, 0x50, 0x2B, 0x71] ++ List.replicate dcsCap 0x34 ++ [ESC, STFinal]) =
      true := by
  native_decide

def apcPayload : Bytes := List.replicate 300 0x41 ++ [0x9B, 0x63] ++ List.replicate 300 0x42

def kittyApc : Bytes := [ESC, 0x5F, 0x47] ++ apcPayload ++ [ESC, STFinal]

def otherApc : Bytes := [ESC, 0x5F] ++ apcPayload ++ [ESC, STFinal]

example : passthroughWhole profileVt kittyApc = true := by native_decide

example : withheldWhole profileVt otherApc = true := by native_decide

def sixelPayload : Bytes := List.replicate 3000 0x23 ++ [0x9B, 0x63] ++ List.replicate 3000 0x7E

def sixel : Bytes := [ESC, 0x50, 0x71] ++ sixelPayload ++ [ESC, STFinal]

example : passthroughWhole profileVt sixel = true := by native_decide

def longOsc : Bytes := osc ("8;;" ++ String.ofList (List.replicate oscCap 'a')) false

def longUnknownOsc : Bytes := [ESC, 0x5D] ++ List.replicate oscCap 0x41 ++ [BEL]

def longCsi : Bytes := [ESC, 0x5B] ++ List.replicate csiCap 0x30 ++ [0x7A]

example : passthroughWhole profileVt longOsc = true := by native_decide

def heldAt (v : Vt) (seq : Bytes) (is : List Nat) : Bool :=
  is.all fun i =>
    let r := feed v .ground (seq.take i)
    r.visible == [] && (i ≤ oscCap || (finish r.scan).1 == [])

def heldWhole (v : Vt) (seq : Bytes) : Bool := heldAt v seq (List.range seq.length)

example : heldWhole profileVt longOsc = true := by native_decide

example : withheldWhole profileVt longUnknownOsc = true := by native_decide

example : withheldWhole profileVt longCsi = true := by native_decide

example :
    Stream.oscKind "2;x".toUTF8.toList = some .title ∧
      Stream.oscKind "0;x".toUTF8.toList = some .title ∧
      Stream.oscKind "52;c;aGk=".toUTF8.toList = some .data ∧
      Stream.oscKind "1337;File=inline=1:aGk=".toUTF8.toList = some .data ∧
      Stream.oscKind "1337;MultipartFile=inline=1".toUTF8.toList = some .data ∧
      Stream.oscKind "1337;FilePart=aGk=".toUTF8.toList = some .data ∧
      Stream.oscKind "1337;FileEnd".toUTF8.toList = some .data ∧
      Stream.oscKind "8;;https://x".toUTF8.toList = some .control ∧
      Stream.oscKind "9;done".toUTF8.toList = some .control ∧
      Stream.oscKind "133;C;cmdline=ls".toUTF8.toList = some .control ∧
      Stream.oscKind "4;1;rgb:f/0/0".toUTF8.toList = some .control ∧
      Stream.oscKind "52;c;?".toUTF8.toList = none ∧
      Stream.oscKind "50;font".toUTF8.toList = none ∧ Stream.oscKind "x".toUTF8.toList = none := by
  native_decide

def fedChunks (v : Vt) (seq : Bytes) (k : Nat) : List (Result Vt) :=
  ((List.range ((seq.length + k - 1) / k)).foldl
          (fun (acc : Vt × Scan × List (Result Vt)) i =>
            let r := feed acc.1 acc.2.1 ((seq.drop (i * k)).take k)
            (r.vt, r.scan, r :: acc.2.2))
          (v, .ground, [])).2.2.reverse

def seenChunked (v : Vt) (seq : Bytes) (k : Nat) : Bytes × Bool × Scan :=
  let rs := fedChunks v seq k
  (rs.flatMap (·.visible), rs.any (·.asks), (rs.getLast?.map (·.scan)).getD .ground)

def longTitle : Bytes := osc ("2;" ++ String.ofList (List.replicate 3000 'x')) false

def keptTitle : String := String.ofList (List.replicate 2042 'x')

example :
    seenAtSplit profileVt longTitle 0 = (osc ("2;" ++ keptTitle) false, [], .ground) ∧
      seenAtSplit profileVt longTitle 300 = (osc ("2;" ++ keptTitle) false, [], .ground) ∧
      seenAtSplit profileVt longTitle 3003 = (osc ("2;" ++ keptTitle) false, [], .ground) ∧
      (feed profileVt .ground longTitle).vt.windowTitle = keptTitle ∧
      ((Vt.init 80 24).feed (osc ("2;" ++ keptTitle) false)).windowTitle = keptTitle := by
  native_decide

example :
    heldAt profileVt longTitle [0, 3, 256, 257, 258, 1000, 2049, 2050, 2051, 2052, 3000, 3004] =
      true := by
  native_decide

def cutTitle : Bytes :=
  osc
    ("2;" ++ String.ofList (List.replicate (Vt.oscKept - 3) 'x') ++ "é" ++
      String.ofList (List.replicate 100 'x'))
    false

def flagTitle : Bytes :=
  osc
    ("2;" ++ String.ofList (List.replicate 2038 'x') ++ "🇫🇷" ++
      String.ofList (List.replicate 10 'x'))
    false

def flagKept : String := String.ofList (List.replicate 2038 'x')

example :
    seenAtSplit profileVt cutTitle 0 = (osc ("2;" ++ keptTitle) false, [], .ground) ∧
      seenAtSplit profileVt cutTitle 1000 = (osc ("2;" ++ keptTitle) false, [], .ground) ∧
      (feed profileVt .ground cutTitle).vt.windowTitle = keptTitle ∧
      seenAtSplit profileVt flagTitle 0 = (osc ("2;" ++ flagKept) false, [], .ground) ∧
      seenAtSplit profileVt flagTitle 2045 = (osc ("2;" ++ flagKept) false, [], .ground) ∧
      (feed profileVt .ground flagTitle).vt.windowTitle = flagKept := by
  native_decide

def clipOf (n : Nat) (st : Bool) : Bytes := osc ("52;c;" ++ String.ofList (List.replicate n 'A')) st

example :
    heldWhole profileVt (clipOf 300 true) = true ∧
      passthroughWhole profileVt (clipOf 300 true) = true ∧
      passthroughWhole profileVt (clipOf 300 false) = true := by
  native_decide

def bigClip : Bytes := clipOf 70000 false

def bigFile : Bytes := osc ("1337;File=inline=1:" ++ String.ofList (List.replicate 70000 'A')) true

def bigLink : Bytes := osc ("8;;" ++ String.ofList (List.replicate 70000 'a')) false

def bigNotice : Bytes := osc ("9;" ++ String.ofList (List.replicate 70000 'a')) true

example :
    seenChunked profileVt bigClip 4096 = (bigClip, false, .ground) ∧
      seenChunked profileVt bigFile 4096 = (bigFile, false, .ground) ∧
      seenChunked profileVt bigLink 4096 = ([], false, .ground) ∧
      seenChunked profileVt bigNotice 4096 = ([], false, .ground) := by
  native_decide

example :
    (seenChunked profileVt (bigClip.take holdCap) 4096).1 = [] ∧
      (seenChunked profileVt (bigClip.take (holdCap + 1)) 4096).1 = bigClip.take (holdCap + 1) := by
  native_decide

def wrappedClip (st : Bool) : Bytes :=
  osc
    ("52;c;" ++ String.ofList (List.replicate 76 'Q') ++ "\n" ++
      String.ofList (List.replicate 4 'Q'))
    st

example :
    (feed profileVt .ground (wrappedClip false)).clips =
        [some { selection := "c", data := String.ofList (List.replicate 80 'Q') }] ∧
      (feed profileVt .ground (wrappedClip true)).clips =
        [some { selection := "c", data := String.ofList (List.replicate 80 'Q') }] ∧
      (feed profileVt .ground (wrappedClip false)).visible =
        osc ("52;c;" ++ String.ofList (List.replicate 80 'Q')) false ∧
      (feed profileVt .ground (wrappedClip true)).visible =
        osc ("52;c;" ++ String.ofList (List.replicate 80 'Q')) true := by
  native_decide

example :
    (feed profileVt .ground bigClip).clips = [none] ∧
      (feed profileVt .ground bigFile).clips = [] ∧
      (feed profileVt .ground ((clipOf 10 false).dropLast ++ [0x18])).clips = [] := by
  native_decide

def lateSelection : Bytes := osc ("52;" ++ String.ofList (List.replicate 300 'c') ++ ";aGk=") false

example :
    lateSelection.length = 311 ∧
      heldWhole profileVt lateSelection = true ∧
      (feed profileVt .ground lateSelection).visible = lateSelection ∧
      (feed profileVt .ground lateSelection).clips =
        [some { selection := String.ofList (List.replicate 300 'c'), data := "aGk=" }] := by
  native_decide

def bigSelection (semi : Bool) : Bytes :=
  osc ("52;" ++ String.ofList (List.replicate 70000 'c') ++ if semi then ";aGk=" else "") false

example :
    seenChunked profileVt (bigSelection false) 4096 = (bigSelection false, false, .ground) ∧
      (feed profileVt .ground (bigSelection false)).clips = [none] ∧
      seenChunked profileVt (bigSelection true) 4096 = (bigSelection true, false, .ground) ∧
      (feed profileVt .ground (bigSelection true)).clips = [none] := by
  native_decide

example :
    seenAllSplits profileVt (csiOf "1;10m") (csiOf "1m", [], .ground) = true ∧
      withheldAllSplits profileVt (csiOf "10m") = true ∧
      seenAllSplits profileVt (csiOf "?25;9001h") (csiOf "?25h", [], .ground) = true ∧
      withheldAllSplits profileVt (csiOf "?9001h") = true ∧
      seenAllSplits profileVt [ESC, 0x28, 0x41] ([ESC, 0x28, 0x42], [], .ground) = true ∧
      seenAllSplits profileVt [ESC, 0x5B, 0xB1, 0x6D] (csiOf "1m", [], .ground) = true := by
  native_decide

example :
    seenAllSplits profileVt [0x61, ESC, 0x5B, 0x33, 0x62]
          ([0x61, 0x61] ++ csiOf "2b", [], .ground) =
        true ∧
      seenAllSplits profileVt [0x61, 0x1A] ([0x61, 0x18, 0xE2, 0x90, 0xA6], [], .ground) =
        true := by
  native_decide

example :
    seenAllSplits (Vt.init 4 2) ([0x61] ++ csiOf "20b")
        ([0x61, 0x61] ++ csiOf "2b" ++ [0x61] ++ csiOf "3b" ++ [0x61], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt ([0x65, 0xCC, 0x81] ++ csiOf "3b")
        ([0x65, 0xCC, 0x81, 0x65] ++ csiOf "2b", [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits (Vt.init 4 1) ([0xF0, 0x9F, 0x87, 0xAB, 0xF0, 0x9F, 0x87, 0xB7] ++ csiOf "1b")
          ([0xF0, 0x9F, 0x87, 0xAB, 0xF0, 0x9F, 0x87, 0xB7, 0xF0, 0x9F, 0x87, 0xAB], [], .ground) =
        true ∧
      Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes Vt.getSlots
          Vt.repeats (Vt.init 4 1)
          [.char (Char.ofNat 0x1F1EB), .char (Char.ofNat 0x1F1F7), .csi none [1] 0x62] =
        [0xF0, 0x9F, 0x87, 0xAB, 0xF0, 0x9F, 0x87, 0xB7, 0xF0, 0x9F, 0x87, 0xAB] :=
  ⟨by native_decide, by decide +kernel⟩

example :
    seenAllSplits (Vt.init 4 1) ([0xF0, 0x9F, 0x87, 0xA6] ++ csiOf "3b")
          ([0xF0, 0x9F, 0x87, 0xA6, 0xF0, 0x9F, 0x87, 0xA6, 0xF0, 0x9F, 0x87, 0xA6] ++ csiOf "1b",
            [], .ground) =
        true ∧
      (((Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6, 0x1B, 0x5B, 0x33, 0x62]).getRow 0).toList.map
          (fun c => (c.base, c.marks, c.width)) =
        [(Char.ofNat 0x1F1E6, [Char.ofNat 0x1F1E6], 2), (' ', [], 0),
          (Char.ofNat 0x1F1E6, [Char.ofNat 0x1F1E6], 2), (' ', [], 0)] ∧
      ((Vt.feed { (Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6] with last := none }
                  (Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes
                    Vt.getSlots Vt.repeats ((Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6])
                    [.csi none [3] 0x62])).getRow
              0).toList.map
          (fun c => (c.base, c.marks, c.width)) =
        [(Char.ofNat 0x1F1E6, [Char.ofNat 0x1F1E6], 2), (' ', [], 0),
          (Char.ofNat 0x1F1E6, [Char.ofNat 0x1F1E6], 2), (' ', [], 0)] ∧
      (Vt.feed { (Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6] with last := none }
              (Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes
                Vt.getSlots Vt.repeats ((Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6])
                [.csi none [3] 0x62])).getRow
          0 =
        ((Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6, 0x1B, 0x5B, 0x33, 0x62]).getRow 0 ∧
      ({ (Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6] with last := none } : Vt).grid =
        ((Vt.init 4 1).feed (synced ((Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6]))).grid ∧
      ({ (Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6] with last := none } : Vt).cursor =
        ((Vt.init 4 1).feed (synced ((Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6]))).cursor ∧
      ({ (Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6] with last := none } : Vt).last =
        ((Vt.init 4 1).feed (synced ((Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6]))).last :=
  ⟨by native_decide, by decide +kernel, by decide +kernel, by native_decide, by native_decide⟩

example :
    seenAllSplits (Vt.init 10 2) ("12345678x".toUTF8.toList ++ csiOf "5b")
        ("12345678x".toUTF8.toList ++ [0x78, 0x78] ++ csiOf "3b", [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt (csiOf "2;0r") (csiOf "2r", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "0;0r") (csiOf "r", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf ";0r") (csiOf "r", [], .ground) = true ∧
      passthroughAllSplits profileVt (csiOf "2r") = true ∧
      passthroughAllSplits profileVt (csiOf "2;5r") = true := by
  native_decide

example :
    seenAllSplits profileVt (csiOf "7 q") (csiOf "0 q" ++ csiOf "?12l", [], .ground) = true := by
  native_decide

example :
    seenAllSplits profileVt (csiOf " q") (csiOf "0 q", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "1;2 q") (csiOf "1 q", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "1:2 q") (csiOf "1 q", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "1; q") (csiOf "1 q", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf ";5 q") (csiOf "0 q", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "7;1 q") (csiOf "0 q" ++ csiOf "?12l", [], .ground) = true ∧
      withheldAllSplits profileVt (csiOf "9;1 q") = true ∧
      passthroughAllSplits profileVt (csiOf "0 q") = true ∧
      passthroughAllSplits profileVt (csiOf "01 q") = true ∧
      passthroughAllSplits profileVt (csiOf "6 q") = true ∧
      ((profileVt.feed (csiOf "6 q")).feed (csiOf " q")).modes ==
        ((profileVt.feed (csiOf "6 q")).feed (csiOf "0 q")).modes ∧
      ((profileVt.feed (csiOf "6 q")).feed (csiOf "1;2 q")).modes ==
        ((profileVt.feed (csiOf "6 q")).feed (csiOf "1 q")).modes ∧
      ((profileVt.feed (csiOf "6 q")).feed (csiOf ";5 q")).modes ==
        ((profileVt.feed (csiOf "6 q")).feed (csiOf "0 q")).modes := by
  native_decide

example :
    seenAllSplits profileVt (csiOf "1u") (csiOf "u", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "0u") (csiOf "u", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "1;2u") (csiOf "u", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "1:2u") (csiOf "u", [], .ground) = true ∧
      passthroughAllSplits profileVt (csiOf "u") = true ∧
      ((profileVt.feed ([ESC, 0x37] ++ "ab".toUTF8.toList)).feed (csiOf "1u")).cursorPos ==
        ((profileVt.feed ([ESC, 0x37] ++ "ab".toUTF8.toList)).feed (csiOf "u")).cursorPos := by
  native_decide

example :
    seenAllSplits profileVt (csiOf "58;5;38;5;300m") (csiOf "58:5:38;5m", [], .ground) = true ∧
      ((profileVt.feed (csiOf "58;5;38;5;300m")).pen == (profileVt.feed (csiOf "58:5:38;5m")).pen) =
        true := by
  native_decide

example :
    seenAllSplits profileVt (csiOf "58;5;1m") (csiOf "58:5:1m", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "58;2;255;0;0m") (csiOf "58:2::255:0:0m", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "1;58;2;255;0;0;4m")
          (csiOf "1;58:2::255:0:0;4m", [], .ground) =
        true ∧
      seenAllSplits profileVt (csiOf "58:2:0:1:2:3m") (csiOf "58:2::1:2:3m", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "58:2:1:2:3m") (csiOf "58:2::1:2:3m", [], .ground) = true ∧
      passthroughAllSplits profileVt (csiOf "58:5:1m") = true ∧
      passthroughAllSplits profileVt (csiOf "58:2::255:0:0m") = true ∧
      ((profileVt.feed (csiOf "1;58;2;255;0;0;4m")).pen ==
          (profileVt.feed (csiOf "1;58:2::255:0:0;4m")).pen) =
        true := by
  native_decide

example :
    seenAllSplits profileVt (csiOf "58:5;1m") (csiOf "1m", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "38:5;1m") (csiOf "1m", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "58:2;3;9;7m") (csiOf "3;9;7m", [], .ground) = true ∧
      ((profileVt.feed (csiOf "58:5;1m")).pen == (profileVt.feed (csiOf "1m")).pen) = true ∧
      ((profileVt.feed (csiOf "38:5;1m")).pen == (profileVt.feed (csiOf "1m")).pen) = true := by
  native_decide

def boldAfter58 (head : String) : Bytes :=
  csiOf (head ++ String.join (List.replicate 25 ";1") ++ "m")

example :
    seenAllSplits profileVt (boldAfter58 "58;2;1;2;3") (boldAfter58 "58:2:1:2:3", [], .ground) =
        true ∧
      ((profileVt.feed (boldAfter58 "58;2;1;2;3")).pen == (profileVt.feed (csiOf "1m")).pen) =
        true := by
  native_decide

example :
    passthroughAllSplits profileVt (csiOf ";5H") = true ∧
      passthroughAllSplits profileVt (csiOf "05A") = true ∧
      passthroughAllSplits profileVt (csiOf "2 q") = true ∧
      seenAllSplits profileVt (csiOf "01m") (csiOf "1m", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf ";1m") (csiOf "0;1m", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "38:5:1m") (csiOf "38;5;1m", [], .ground) = true ∧
      withheldAllSplits profileVt (csiOf "1 z") = true := by
  native_decide

def longestCsi : Bytes := [ESC, 0x5B] ++ List.replicate (csiCap - 3) 0x30 ++ [0x31, 0x6D]

example :
    (longestCsi.length = csiCap + 1) ∧
      seenAllSplits profileVt longestCsi (csiOf "1m", [], .ground) = true ∧
      seenAllSplits profileVt ([ESC, 0x5B, 0x30] ++ longestCsi.drop 2) (csiOf "1m", [], .ground) =
        true := by
  native_decide

def zeros (n : Nat) : Bytes := List.replicate n 0x30

def padded (pre : String) (n : Nat) (post : String) : Bytes :=
  csiOf pre ++ zeros n ++ post.toUTF8.toList

example :
    seenAllSplits profileVt (padded "" 200 "1m") (csiOf "1m", [], .ground) = true ∧
      seenAllSplits profileVt (padded "" 200 "3 q") (csiOf "3 q", [], .ground) = true ∧
      seenAllSplits profileVt (padded "" 200 "1\x07;2H") ([BEL] ++ csiOf "1;2H", [], .ground) =
        true := by
  native_decide

example : withheldAllSplits profileVt (padded ">" 200 "4;2m") = true := by native_decide

example :
    withheldAllSplits profileVt (padded "" 200 ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;!p") = true ∧
      withheldAllSplits profileVt (padded "" 200 " 3q") = true ∧
      withheldAllSplits profileVt (padded "?" 200 "6n") = true := by
  native_decide

example :
    seenAllSplits profileVt ([0x61] ++ padded "" 200 "5b")
          ([0x61, 0x61] ++ csiOf "4b", [], .ground) =
        true ∧
      seenAllSplits profileVt ([0x61] ++ (padded "" 200 "5b").dropLast ++ [0xE2])
          ([0x61, 0x61] ++ csiOf "4b", [], .ground) =
        true := by
  native_decide

def maxParams : Bytes :=
  (List.replicate 29 [0x36, 0x35, 0x35, 0x33, 0x35, 0x3B]).flatten ++ [0x36, 0x35, 0x35, 0x33, 0x35]

example :
    (Stream.Token.seq maxParams [] 0x48).Ok ∧
      (Stream.Token.seq maxParams [] 0x48).bytes.length = 182 ∧
      ¬2 + maxParams.length ≤ 128 ∧
      (match Stream.longVerdict (Stream.Csi.read maxParams) 0x48 with
        | .rewrites b => b == (Stream.Token.seq maxParams [] 0x48).bytes
        | _ => false) =
        true ∧
      (Stream.Token.seq maxParams [] 0x48).passes = true := by
  constructor
  · unfold Stream.Token.Ok; decide +kernel
  · decide +kernel

def fffd : Bytes := [0xEF, 0xBF, 0xBD]

def fffds : Bytes → Nat
  | 0xEF :: 0xBF :: 0xBD :: rest => fffds rest + 1
  | _ :: rest => fffds rest
  | [] => 0

def drawnFffds (v : Vt) : Nat := ((v.getRow 0).toList.filter (·.base == '\uFFFD')).length

def fffdsAtSplit (v : Vt) (seq : Bytes) (i : Nat) : Nat × Nat × Bool :=
  let a := feed v .ground (seq.take i)
  let b := feed a.vt a.scan (seq.drop i)
  let shown := a.visible ++ b.visible
  (fffds shown, drawnFffds b.vt, (String.fromUTF8? ⟨shown.toArray⟩).isSome)

def fffdsAllSplits (v : Vt) (seq : Bytes) (n : Nat) : Bool :=
  (List.range (seq.length + 1)).all fun i => fffdsAtSplit v seq i == (n, n, true)

example :
    seenAllSplits profileVt [0x61, 0x80, 0x62] ([0x61] ++ fffd ++ [0x62], [], .ground) = true ∧
      seenAllSplits profileVt [0xFF] (fffd, [], .ground) = true ∧
      seenAllSplits profileVt [0xC0, 0x41] (fffd ++ [0x41], [], .ground) = true := by
  native_decide

example :
    seenAllSplits (Vt.init 8 1) [0xE2, 0x82, 0x41] (fffd ++ [0x41], [], .ground) = true ∧
      fffdsAllSplits (Vt.init 8 1) [0xE2, 0x82, 0x41] 1 = true := by
  native_decide

example :
    fffdsAllSplits (Vt.init 8 1) [0xF0, 0x80, 0x80] 3 = true ∧
      passthroughAllSplits profileVt [0xE2, 0x82, 0xAC] = true := by
  native_decide

def goodXtget : Bytes := [ESC, 0x50, 0x2B, 0x71, 0x35, 0x34, 0x34, 0x65, ESC, STFinal]

def evilXtget : Bytes :=
  [ESC, 0x50, 0x2B, 0x71, 0x35, 0x34, 0x0D, 0x3B, 0x69, 0x64, 0x3E, 0x78, 0x0D, ESC, STFinal]

example :
    (feed profileVt .ground goodXtget).replies =
      [ESC, 0x50, 0x30, 0x2B, 0x72, 0x35, 0x34, 0x34, 0x65, ESC, STFinal] := by
  native_decide

example :
    (feed profileVt .ground evilXtget).replies =
      [ESC, 0x50, 0x30, 0x2B, 0x72, 0x35, 0x34, 0x3B, 0x64, ESC, STFinal] := by
  native_decide

example : evilXtget.contains 0x0D = true := by native_decide

def heardAtSplit (v : Vt) (seq : Bytes) (i : Nat) : Bool × Option Bytes :=
  let a := feed v .ground (seq.take i)
  let b := feed a.vt a.scan (seq.drop i)
  (a.asks || b.asks, b.notice.or a.notice)

def heardAllSplits (v : Vt) (seq : Bytes) (expected : Bool × Option Bytes) : Bool :=
  (List.range (seq.length + 1)).all fun i => heardAtSplit v seq i == expected

example : heardAllSplits profileVt [0x61, BEL, 0x62] (true, none) = true := by native_decide

example : heardAllSplits profileVt [ESC, BEL] (true, none) = true := by native_decide

example : heardAllSplits profileVt [ESC, 0x5B, 0x31, BEL, 0x6D] (true, none) = true := by
  native_decide

example : heardAllSplits profileVt (osc "2;title" false) (false, none) = true := by native_decide

example :
    heardAllSplits profileVt [ESC, 0x5F, 0x61, BEL, 0x62, ESC, STFinal] (true, none) = true := by
  native_decide

example : heardAllSplits profileVt [ESC, 0x50, 0x71, BEL, ESC, STFinal] (true, none) = true := by
  native_decide

example : heardAllSplits profileVt [ESC, 0x5E, 0x61, BEL, ESC, STFinal] (true, none) = true := by
  native_decide

example :
    heardAllSplits profileVt [ESC, 0x58, 0x61, BEL, 0x62, ESC, STFinal] (false, none) = true := by
  native_decide

example : heardAllSplits profileVt [ESC, 0x5D, 0x32, 0x3B, ESC, BEL] (false, none) = true := by
  native_decide

example :
    heardAllSplits profileVt (osc "9;edit src/Foo.lean?" false)
        (true, some "edit src/Foo.lean?".toUTF8.toList) =
      true := by
  native_decide

example :
    heardAllSplits profileVt (osc "9;done" true) (true, some "done".toUTF8.toList) = true := by
  native_decide

example : heardAllSplits profileVt (osc "9;4;1;50" false) (false, none) = true := by native_decide

example : heardAllSplits profileVt (osc "9;10;x" true) (false, none) = true := by native_decide

example : heardAllSplits profileVt (osc "9;5" false) (true, some [0x35]) = true := by native_decide

example :
    heardAllSplits profileVt (osc "777;notify;Claude;needs you; now" true)
        (true, some "Claude: needs you; now".toUTF8.toList) =
      true := by
  native_decide

example :
    heardAllSplits profileVt (osc "777;notify;;body" false) (true, some "body".toUTF8.toList) =
      true := by
  native_decide

example : heardAllSplits profileVt (osc "777;other;x" false) (false, none) = true := by
  native_decide

example :
    heardAllSplits profileVt (osc "9;first" false ++ [0x78] ++ osc "9;second" true)
        (true, some "second".toUTF8.toList) =
      true := by
  native_decide

example : passthroughAllSplits profileVt (osc "9;edit src/Foo.lean?" false) = true := by
  native_decide

def longNotice : Bytes := osc ("9;" ++ String.ofList (List.replicate 300 'a')) false

example :
    heardAllSplits profileVt longNotice (true, some (List.replicate (oscCap - 4) 0x61)) = true := by
  native_decide

example : passthroughWhole profileVt longNotice = true := by native_decide

def progressAtSplit (v : Vt) (seq : Bytes) (i : Nat) : Option (Option Progress) :=
  let a := feed v .ground (seq.take i)
  (feed a.vt a.scan (seq.drop i)).progress.or a.progress

def progressAllSplits (v : Vt) (seq : Bytes) (expected : Option (Option Progress)) : Bool :=
  (List.range (seq.length + 1)).all fun i => progressAtSplit v seq i == expected

example : progressAllSplits profileVt (osc "9;4;3;" false) (some (some .indeterminate)) = true := by
  native_decide

example : progressAllSplits profileVt (osc "9;4;0;" false) (some none) = true := by native_decide

example : progressAllSplits profileVt (osc "9;4;0" true) (some none) = true := by native_decide

example : progressAllSplits profileVt (osc "9;4;1;50" false) (some (some .normal)) = true := by
  native_decide

example : progressAllSplits profileVt (osc "9;4;2" true) (some (some .error)) = true := by
  native_decide

example : progressAllSplits profileVt (osc "9;4;4;10" false) (some (some .paused)) = true := by
  native_decide

example : progressAllSplits profileVt (osc "9;4;5" false) none = true := by native_decide

example : progressAllSplits profileVt (osc "9;4;33" false) none = true := by native_decide

example : progressAllSplits profileVt (osc "9;4" false) none = true := by native_decide

example : progressAllSplits profileVt (osc "9;10;3" false) none = true := by native_decide

example : progressAllSplits profileVt (osc "9;done" false) none = true := by native_decide

example : progressAllSplits profileVt (osc "2;9;4;3" false) none = true := by native_decide

example :
    progressAllSplits profileVt (osc "9;4;3;" false ++ [0x78] ++ osc "9;4;0;" true) (some none) =
      true := by
  native_decide

example : passthroughAllSplits profileVt (osc "9;4;3;" false) = true := by native_decide

example : heardAllSplits profileVt (osc "9;4;3;" false) (false, none) = true := by native_decide

def linesAtSplit (v : Vt) (seq : Bytes) (i : Nat) : Bool :=
  let a := feed v .ground (seq.take i)
  a.lines || (feed a.vt a.scan (seq.drop i)).lines

def linesAllSplits (v : Vt) (seq : Bytes) (expected : Bool) : Bool :=
  (List.range (seq.length + 1)).all fun i => linesAtSplit v seq i == expected

def shortVt : Vt := Vt.init 4 2

example : linesAllSplits shortVt [0x61, 0x0D, 0x0A, 0x62, 0x0D, 0x0A, 0x63] true = true := by
  native_decide

example : linesAllSplits shortVt [0x61, 0x0D, 0x0A, 0x62] false = true := by native_decide

example :
    linesAllSplits shortVt ([0x0D, 0x61, 0x0D, 0x62, 0x0D, 0x63] ++ osc "0;spin" false) false =
      true := by
  native_decide

example : linesAllSplits shortVt [ESC, 0x5B, 0x32, 0x4A, ESC, 0x5B, 0x48, 0x78] false = true := by
  native_decide

example :
    linesAllSplits (shortVt.feed [ESC, 0x5B, 0x3F, 0x31, 0x30, 0x34, 0x39, 0x68])
        [0x0A, 0x0A, 0x0A, 0x0A] false =
      true := by
  native_decide

example : (feed (shortVt.feed (List.replicate (sbCap + 4) 0x0A)) .ground [0x0A]).lines = true := by
  native_decide

def marksAtSplit (v : Vt) (seq : Bytes) (i : Nat) : List Mark :=
  let a := feed v .ground (seq.take i)
  a.marks ++ (feed a.vt a.scan (seq.drop i)).marks

def marksAllSplits (v : Vt) (seq : Bytes) (expected : List Mark) : Bool :=
  (List.range (seq.length + 1)).all fun i => marksAtSplit v seq i == expected

def line (text : String) (whole : Bool := true) : Cmdline := { bytes := text.toUTF8.toList, whole }

example : marksAllSplits profileVt (osc "133;A" false) [.prompt] = true := by native_decide

example : marksAllSplits profileVt (osc "133;A;click_events=1" true) [.prompt] = true := by
  native_decide

example : marksAllSplits profileVt (osc "133;B" false) [.input] = true := by native_decide

example :
    marksAllSplits profileVt (osc "9;4;3" false) [.declares (some .indeterminate)] = true ∧
      marksAllSplits profileVt (osc "9;4;1;50" true) [.declares (some .normal)] = true ∧
      marksAllSplits profileVt (osc "9;4;0" false) [.declares none] = true ∧
      marksAllSplits profileVt (osc "9;4;0;" true) [.declares none] = true ∧
      marksAllSplits profileVt (osc "9;done" false) [] = true := by
  native_decide

example : marksAllSplits profileVt (osc "133;C" true) [.runs {}] = true := by native_decide

example :
    marksAllSplits profileVt (osc "133;C;cmdline_url=true" false) [.runs (line "true")] = true := by
  native_decide

example :
    marksAllSplits profileVt
        (osc
          "133;C;cmdline_url=make%20test%3B%20echo%20%24HOME%20%C3%A9%20~/x%20a%2Bb%20100%25%20%22q%22%20%28p%29"
          true)
        [.runs (line "make test; echo $HOME é ~/x a+b 100% \"q\" (p)")] =
      true := by
  native_decide

example :
    marksAllSplits profileVt
        (osc
          "133;C;cmdline=make\\ test\\;\\ echo\\ \\$HOME\\ é\\ ~/x\\ a+b\\ 100%\\ \\\"q\\\"\\ \\(p\\)"
          false)
        [.runs (line "make test; echo $HOME é ~/x a+b 100% \"q\" (p)")] =
      true := by
  native_decide

example :
    marksAllSplits profileVt (osc "133;C;cmdline=$'a\\tb\\nc\\Ed'" true)
          [.runs (line "a\tb\nc\x1bd")] =
        true ∧
      marksAllSplits profileVt (osc "133;C;cmdline=a$'\\t'b$'\\n'c$'\\033'd" false)
          [.runs (line "a\tb\nc\x1bd")] =
        true := by
  native_decide

example : marksAllSplits profileVt (osc "133;C;cmdline=''" false) [.runs (line "")] = true := by
  native_decide

example :
    marksAllSplits profileVt (osc "133;C;cmdline_url=ls;aid=1" false) [.runs (line "ls")] = true ∧
      marksAllSplits profileVt (osc "133;C;aid=1;cmdline=ls" true) [.runs (line "ls")] = true := by
  native_decide

example :
    marksAllSplits profileVt (osc "133;C;cmdline_url=make%2" false) [.runs (line "make" false)] =
        true ∧
      marksAllSplits profileVt (osc "133;C;cmdline=make test" false) [.runs (line "make" false)] =
        true ∧
      marksAllSplits profileVt (osc "133;C;cmdline='make" true) [.runs (line "make" false)] =
        true := by
  native_decide

example :
    marksAllSplits profileVt (osc "133;D;0" false) [.finished (some 0)] = true ∧
      marksAllSplits profileVt (osc "133;D" true) [.finished none] = true ∧
      marksAllSplits profileVt (osc "133;D;130;aid=7" false) [.finished (some 130)] = true ∧
      marksAllSplits profileVt (osc "133;D;x" false) [.finished none] = true ∧
      marksAllSplits profileVt (osc "133;D;" false) [.finished none] = true := by
  native_decide

example :
    marksAllSplits profileVt (osc "133;E" false) [] = true ∧
      marksAllSplits profileVt (osc "133;AB" false) [] = true ∧
      marksAllSplits profileVt (osc "1330;A" false) [] = true ∧
      marksAllSplits profileVt (osc "2;133;A" true) [] = true ∧
      marksAllSplits profileVt (osc "9;133;D;0" false) [] = true := by
  native_decide

example :
    marksAllSplits profileVt
        (osc "133;C;cmdline_url=ls" false ++ "out\r\n".toUTF8.toList ++ osc "133;D;0" true ++
          osc "133;A" false)
        [.runs (line "ls"), .finished (some 0), .prompt] =
      true := by
  native_decide

example : passthroughAllSplits profileVt (osc "133;C;cmdline_url=true" false) = true := by
  native_decide

def longMark : Bytes := osc ("133;C;cmdline_url=" ++ String.ofList (List.replicate 300 'a')) false

example :
    marksAllSplits profileVt longMark
        [.runs { bytes := List.replicate (oscCap - 20) 0x61, whole := false }] =
      true := by
  native_decide

example : passthroughWhole profileVt longMark = true := by native_decide

example :
    seenAllSplits profileVt [ESC, 0x5B, 0x36, 0x18] ([ESC, 0x5B, 0x36, 0x18], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5D, 0x39, 0x3B, 0x68, 0x1A]
        ([ESC, 0x5D, 0x39, 0x3B, 0x68, 0x18, 0xE2, 0x90, 0xA6], [], .ground) =
      true := by
  native_decide

example : heardAllSplits profileVt [ESC, 0x5D, 0x39, 0x3B, 0x68, 0x1A] (false, none) = true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5F, 0x47, 0x61, 0x18, 0x62]
        ([ESC, 0x5F, 0x47, 0x61, 0x18, 0x62], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5F, 0x61, 0x18, 0x62] ([0x18, 0x62], [], .ground) = true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x28, 0x1A] ([ESC, 0x28, 0x18, 0xE2, 0x90, 0xA6], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5D, 0x32, 0x3B, 0x78, ESC, 0x37]
        ([ESC, 0x5D, 0x32, 0x3B, 0x78, 0x18, ESC, 0x37], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5F, 0x61, ESC, 0x37] ([ESC, 0x37], [], .ground) = true := by
  native_decide

example :
    seenAllSplits profileVt ([ESC, 0x5D] ++ List.replicate oscCap 0x41 ++ [ESC, 0x37])
        ([ESC, 0x37], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt ([ESC, 0x5D, 0x32, 0x3B] ++ List.replicate oscCap 0x78 ++ [ESC, 0x37])
        ([ESC, 0x37], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5F, 0x61, ESC, 0xFF, 0x62] ([0x62], [], .ground) = true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5F, 0x61, ESC, 0x85, 0x0D] ([0x0D], [], .ground) = true := by
  native_decide

example :
    seenAllSplits profileVt ([ESC, 0x5B] ++ List.replicate csiCap 0x30 ++ [0xFF, 0x62])
        ([0x62], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt
        ([ESC, 0x5D, 0x32, 0x3B] ++ List.replicate oscCap 0x78 ++ [ESC, 0xFF, 0x62])
        ([0x62], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5D, 0x32, 0x3B, 0x78, ESC, 0x0D, STFinal]
        ([0x0D, ESC, 0x5D, 0x32, 0x3B, 0x78, ESC, STFinal], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5D, 0x32, 0x3B, 0x78, ESC, BEL]
        ([ESC, 0x5D, 0x32, 0x3B, 0x78, ESC, STFinal], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5D, 0x31, 0x30, 0x3B, 0x3F, ESC, BEL]
        ([], Stream.oscReply [0x31, 0x30, 0x3B, 0x3F], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5F, 0x47, 0x61, ESC, 0x0D, STFinal]
        ([ESC, 0x5F, 0x47, 0x61, 0x18, 0x0D], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5F, 0x61, ESC, 0x0D, STFinal] ([0x0D], [], .ground) = true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5F, 0x47, 0x61, ESC, 0x5B, 0x36, 0x6E]
        ([ESC, 0x5F, 0x47, 0x61, 0x18], csiAnswer profileVt [ESC, 0x5B, 0x36, 0x6E], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x0D, 0x5B, 0x36, 0x6E]
        ([0x0D], csiAnswer (profileVt.feed [0x0D]) [ESC, 0x5B, 0x36, 0x6E], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5B, 0xB6, 0xEE]
        ([], csiAnswer profileVt [ESC, 0x5B, 0x36, 0x6E], .ground) =
      true := by
  native_decide

example : seenAllSplits profileVt [ESC, 0xB7] ([ESC, 0x37], [], .ground) = true := by native_decide

example : seenAllSplits profileVt [ESC, 0x28, 0xB0] ([ESC, 0x28, 0x30], [], .ground) = true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5B, 0x36, 0x9B, 0x6E]
        ([], csiAnswer profileVt [ESC, 0x5B, 0x36, 0x6E], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5B, 0x36, 0x9B, 0x20]
        ([ESC, 0x5B, 0x36, 0x18, 0x20], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5B, 0x36, 0x9B, 0x18] ([ESC, 0x5B, 0x36, 0x18], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5B, 0x36, 0xFF, 0x6E]
        ([ESC, 0x5B, 0x36, 0x18, 0x6E], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5F, 0x47, 0x61, ESC, 0x85, STFinal]
        ([ESC, 0x5F, 0x47, 0x61, ESC, STFinal], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5F, 0x47, 0x61, BEL, 0x62, ESC, STFinal]
        ([ESC, 0x5F, 0x47, 0x61, 0x62, ESC, STFinal, BEL], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5F, 0x47, 0x61, ESC, BEL, STFinal]
        ([ESC, 0x5F, 0x47, 0x61, ESC, STFinal, BEL], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5F, 0x61, BEL, 0x62, ESC, STFinal] ([BEL], [], .ground) = true ∧
      seenAllSplits profileVt [ESC, 0x5F, 0x61, ESC, BEL, STFinal] ([BEL], [], .ground) = true := by
  native_decide

example : withheldAllSplits profileVt [ESC, 0x58, 0x61, BEL, 0x62, ESC, STFinal] = true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x50, BEL, 0x71, ESC, STFinal]
        ([BEL, ESC, 0x50, 0x71, ESC, STFinal], [], .ground) =
      true := by
  native_decide

def syncSet : Bytes := [ESC, 0x5B, 0x3F, 0x32, 0x30, 0x32, 0x36, 0x3B, 0x31, 0x24, 0x79]

def syncAnswer (v : Vt) : Bytes := (feed v .ground syncAsk).replies

def syncOpen : Vt := (Vt.init 2 1).feed syncBegin

example :
    syncAnswer syncOpen = syncSet ∧
      syncAnswer (syncOpen.resize 3 1) = syncReset ∧
      syncAnswer (syncOpen.resize 2 2) = syncReset ∧
      syncAnswer (syncOpen.resize 2 1) = syncSet ∧
      syncAnswer (syncOpen.resize 2 0) = syncSet ∧
      syncAnswer ((syncOpen.resize 3 1).feed syncBegin) = syncSet := by
  native_decide

def metaSet : Bytes := [ESC, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x68]

def metaAsk : Bytes := [ESC, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x24, 0x70]

def metaReset : Bytes := [ESC, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x3B, 0x34, 0x24, 0x79]

example :
    (feed (Vt.init 2 1) .ground metaSet).visible = [] ∧
      (feed (Vt.init 2 1) .ground metaAsk).replies = metaReset ∧
      (feed (Vt.init 2 1) .ground (metaSet ++ metaAsk)).replies = metaReset := by
  native_decide

end Terminal.Mediation.Tests
