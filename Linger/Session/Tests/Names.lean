module

import all Linger.Session.CoreCode.Names
import Linger.Target.CoreCode.Name
meta import Linger.Session.CoreCode.Names
meta import Linger.Target.CoreCode.Name

/-! # Names fixtures — an entry's bytes, read as linger read them before

`Names.idOf`, which reads the ID an entry's bytes hold, decides a key by `Target.Name.Valid` and
trims by `Names.trimmed`; before the spec stated it, it decided one by `Target.Name.check` and
trimmed by `String.trimAscii`. These evaluate both on every entry below and find them equal: `p1`,
`.1a2b` and `Work-2_x.y+z`, a name, a fresh ID and a name of every kind of character a key holds,
each alone, with each byte from 0x00 to 0x20 and 0x7F before it, after it and on both ends, and
with the UTF-8 of U+0085, U+00A0, U+2028, U+3000 and U+FEFF before it, after it and on both ends,
which neither trims, so that both read none; an empty entry; and one of whitespace alone. The
second name a re-link may take leaves out whole a flag, or a heart and its VS16, that would end
past its room. `native_decide` is allowed here (it is banned only outside the unit tests). -/

namespace Linger.Session.Names.Tests

/-- Whether `key` may key a session's files, as linger decided it before: a name `check` keeps, or a
fresh ID. -/
def validKeyBefore (key : String) : Bool := (Linger.Target.Name.check key).isSome || isFresh key

/-- The ID an entry's bytes hold, as linger read it before: their text when it is UTF-8 and a
key, else that text with `String.trimAscii`'s ASCII whitespace trimmed from its ends when that is
one, and `none` for any other bytes. -/
def idOfBefore (bytes : List UInt8) : Option String :=
  (String.fromUTF8? (ByteArray.mk bytes.toArray)).bind fun text =>
    if validKeyBefore text then some text
    else
      let trimmed := text.trimAscii.toString
      if validKeyBefore trimmed then some trimmed else none

/-- A name, a fresh ID and a name of every kind of character a key holds. -/
def ids : List (List UInt8) := ["p1", ".1a2b", "Work-2_x.y+z"].map (·.toUTF8.data.toList)

/-- Each byte from 0x00 to 0x20, and 0x7F. -/
def blanks : List UInt8 := (List.range 0x21).map Nat.toUInt8 ++ [0x7F]

/-- The UTF-8 of U+0085, U+00A0, U+2028, U+3000 and U+FEFF, spaces and marks beyond ASCII. -/
def wide : List (List UInt8) :=
  [[0xC2, 0x85], [0xC2, 0xA0], [0xE2, 0x80, 0xA8], [0xE3, 0x80, 0x80], [0xEF, 0xBB, 0xBF]]

/-- `id` with `pad` before it, after it and on both ends. -/
def padded (pad id : List UInt8) : List (List UInt8) := [pad ++ id, id ++ pad, pad ++ id ++ pad]

/-- Each ID alone and with each blank byte on its ends. -/
def blanked : List (List UInt8) := ids.flatMap fun id => id :: blanks.flatMap fun b => padded [b] id

/-- Each ID with each wide space on its ends. -/
def widened : List (List UInt8) := ids.flatMap fun id => wide.flatMap fun w => padded w id

example : blanked.length = 309 ∧ widened.length = 45 := by native_decide

/-- Every entry reads as before. -/
example :
    (blanked ++ widened ++ [[], [0x20, 0x09, 0x0D, 0x0A]]).all (fun e => idOf e == idOfBefore e) =
      true := by
  native_decide

/-- An ID with a wide space on an end, an empty entry and one of whitespace alone read none. -/
example : (widened ++ [[], [0x20, 0x09, 0x0D, 0x0A]]).all (fun e => idOf e == none) = true := by
  native_decide

/-- An entry `echo` wrote, its ID and a newline, and one with spaces, tabs and a CRLF around its
ID, read as their ID. -/
example :
    idOf [0x70, 0x31, 0x0A] = some "p1" ∧
      idOf [0x20, 0x09, 0x2E, 0x31, 0x61, 0x32, 0x62, 0x0D, 0x0A] = some ".1a2b" := by
  native_decide

/-- The second name a re-link may take keeps the glyphs of the name it starts from whole: a flag, or
a heart and its VS16, that would end past the room `Target.Name.maxBytes` leaves for `-2` is left
out whole. -/
example :
    relinkCandidate (String.ofList (List.replicate 112 'a') ++ "🇫🇷") 2 =
        String.ofList (List.replicate 112 'a') ++ "-2" ∧
      relinkCandidate (String.ofList (List.replicate 114 'a') ++ "❤\uFE0F") 2 =
        String.ofList (List.replicate 114 'a') ++ "-2" := by
  native_decide

end Linger.Session.Names.Tests
