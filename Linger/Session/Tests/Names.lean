module

import all Linger.Session.CoreCode.Names
import Linger.Target.CoreCode.Name
meta import Linger.Session.CoreCode.Names
meta import Linger.Target.CoreCode.Name

namespace Linger.Session.Names.Tests

def validKeyBefore (key : String) : Bool := (Linger.Target.Name.check key).isSome || isFresh key

def idOfBefore (bytes : List UInt8) : Option String :=
  (String.fromUTF8? (ByteArray.mk bytes.toArray)).bind fun text =>
    if validKeyBefore text then some text
    else
      let trimmed := text.trimAscii.toString
      if validKeyBefore trimmed then some trimmed else none

def ids : List (List UInt8) := ["p1", ".1a2b", "Work-2_x.y+z"].map (·.toUTF8.data.toList)

def blanks : List UInt8 := (List.range 0x21).map Nat.toUInt8 ++ [0x7F]

def wide : List (List UInt8) :=
  [[0xC2, 0x85], [0xC2, 0xA0], [0xE2, 0x80, 0xA8], [0xE3, 0x80, 0x80], [0xEF, 0xBB, 0xBF]]

def padded (pad id : List UInt8) : List (List UInt8) := [pad ++ id, id ++ pad, pad ++ id ++ pad]

def blanked : List (List UInt8) := ids.flatMap fun id => id :: blanks.flatMap fun b => padded [b] id

def widened : List (List UInt8) := ids.flatMap fun id => wide.flatMap fun w => padded w id

example : blanked.length = 309 ∧ widened.length = 45 := by native_decide

example :
    (blanked ++ widened ++ [[], [0x20, 0x09, 0x0D, 0x0A]]).all (fun e => idOf e == idOfBefore e) =
      true := by
  native_decide

example : (widened ++ [[], [0x20, 0x09, 0x0D, 0x0A]]).all (fun e => idOf e == none) = true := by
  native_decide

example :
    idOf [0x70, 0x31, 0x0A] = some "p1" ∧
      idOf [0x20, 0x09, 0x2E, 0x31, 0x61, 0x32, 0x62, 0x0D, 0x0A] = some ".1a2b" := by
  native_decide

example :
    relinkCandidate (String.ofList (List.replicate 112 'a') ++ "🇫🇷") 2 =
        String.ofList (List.replicate 112 'a') ++ "-2" ∧
      relinkCandidate (String.ofList (List.replicate 114 'a') ++ "❤\uFE0F") 2 =
        String.ofList (List.replicate 114 'a') ++ "-2" := by
  native_decide

end Linger.Session.Names.Tests
