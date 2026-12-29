module

import all Linger.Session.CoreCode.Wire
meta import Linger.Session.CoreCode.Wire

namespace Linger.Session.Wire.Tests

example : encode .typed = [0, 0, 0, 0, 0] := by decide

example :
    ((decode ([0, 2, 0, 0, 0, 0x68, 0x69] ++ [22, 1, 0, 0, 0, 7] ++ [23, 1, 0, 0, 0, 0])).2 ==
        [.unknown 0 [0x68, 0x69], .unknown 22 [7], .unknown 23 [0]]) =
      true := by
  native_decide

example : encode (.attach .writable 80 24) = [18, 9, 0, 0, 0, 0, 80, 0, 0, 0, 24, 0, 0, 0] := by
  decide

example : encode (.attach .readOnly 80 24) = [18, 9, 0, 0, 0, 1, 80, 0, 0, 0, 24, 0, 0, 0] := by
  decide

example :
    ((decode [3, 8, 0, 0, 0, 80, 0, 0, 0, 24, 0, 0, 0]).2 ==
        [.unknown 3 [80, 0, 0, 0, 24, 0, 0, 0]]) =
      true := by
  native_decide

example :
    ((decode ([11, 3, 0, 0, 0, 107, 61, 118] ++ [12, 1, 0, 0, 0, 107] ++ [13, 0, 0, 0, 0])).2 ==
        [.unknown 11 [107, 61, 118], .unknown 12 [107], .unknown 13 []]) =
      true := by
  native_decide

example : ((decode [21, 1, 0, 0, 0, 100]).2 == [.unknown 21 [100]]) = true := by native_decide

example :
    ((decode [18, 9, 0, 0, 0, 2, 80, 0, 0, 0, 24, 0, 0, 0]).2 ==
        [.unknown 18 [2, 80, 0, 0, 0, 24, 0, 0, 0]]) =
      true := by
  native_decide

example : ((decode [18, 0, 0, 0, 0]).2 == [.unknown 18 []]) = true := by native_decide

example : (decode (encode (.attach .writable 0 0))).2 == [.attach .writable 0 0] := by native_decide

example : (decode (encode (.attach .readOnly 213 58))).2 == [.attach .readOnly 213 58] := by
  native_decide

example : encode .kill = [5, 0, 0, 0, 0] := by decide

example :
    (let bytes := encode (.attach .writable 80 24) ++ encode (.offer [1, 2, 3]) ++ encode .kill
     let oneShot := (decode bytes).2
      let byteWise :=
        bytes.foldl
          (fun (acc : Decoder × List Msg) b =>
            let (d, ms) := acc.1.feed [b]
            (d, acc.2 ++ ms))
          ({}, [])
      byteWise.2 == oneShot && byteWise.1.buf.isEmpty && !byteWise.1.errored) =
      true := by
  native_decide

def chop7 (l : List UInt8) : List (List UInt8) :=
  if l.length ≤ 7 then [l] else l.take 7 :: chop7 (l.drop 7)
termination_by l.length
decreasing_by simp only [List.length_drop]; omega

example :
    (let bytes := encode (.attach .readOnly 80 24) ++ encode (.offer [1, 2, 3])
                    ++ encode (.upgrade [107, 61, 118]) ++ encode .kill
     let (d, ms) := Decoder.feedAll {} (chop7 bytes)
     ms == (decode bytes).2 && d.buf.isEmpty && !d.errored) = true := by native_decide

example :
    (let (d, ms) := Decoder.feed {} [0, 1, 0, 4, 0]
     d.errored && d.buf.isEmpty && ms.isEmpty) = true := by native_decide

example :
    (let (d, _) := Decoder.feed {} [0, 1, 0, 4, 0]
     let (d2, ms) := d.feed (encode .kill)
     d2.errored && ms.isEmpty) = true := by native_decide

example :
    ((decode ([99, 3, 0, 0, 0, 7, 8, 9] ++ encode .kill)).2 == [.unknown 99 [7, 8, 9], .kill]) =
      true := by
  native_decide

example :
    (let (d, ms) := decode [0, 4, 0, 0, 0, 1, 2]
     ms.isEmpty && !d.errored && d.buf.length == 7) = true := by native_decide

example : (decode (encode (.resize 213 58))).2 == [.resize 213 58] := by native_decide

example : (decode [9, 4, 0, 0, 0, 127, 0, 0, 0]).2 == [.unknown 9 [127, 0, 0, 0]] := by
  native_decide

example : encode (.offer [0x6c, 0x73]) = [28, 2, 0, 0, 0, 0x6c, 0x73] := by decide

example : (decode (encode (.offer [0x6c, 0x73]))).2 == [.offer [0x6c, 0x73]] := by native_decide

example : encode .screen = [16, 0, 0, 0, 0] := by decide

example : (decode (encode .screen)).2 == [.screen] := by native_decide

end Linger.Session.Wire.Tests
