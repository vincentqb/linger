module

import Terminal.CoreCode.Title
meta import Terminal.CoreCode.Title

namespace Terminal.Title.Tests

open Terminal.Vt (Vt Parser)

example :
    payload "a\x1b]2;forged\x07\u009Cb" =
      ['a', '\uFFFD', ']', '2', ';', 'f', 'o', 'r', 'g', 'e', 'd', '\uFFFD', '\uFFFD', 'b'] := by
  native_decide

example : (payload (String.ofList (List.replicate 700 '😀'))).length = 500 := by native_decide

example : update ((Parser.of (Vt.init 1 1)).feed "\x1b]2;half".toUTF8.toList) "linger" = [] := by
  native_decide

example : update ((Parser.of (Vt.init 1 1)).feed "\x1bPgraphics".toUTF8.toList) "linger" = [] := by
  native_decide

example : update ((Parser.of (Vt.init 1 1)).feed [0xE2, 0x82]) "linger" = [] := by native_decide

example : update ((Parser.of (Vt.init 1 1)).feed [0xE2, 0x82, 0xAC]) "linger" = ansi "linger" := by
  native_decide

example :
    (((Parser.of (Vt.init 1 1)).feed "\x1b]2;half".toUTF8.toList).feed
          " title\x1b\\".toUTF8.toList).windowTitle =
      "half title" := by
  native_decide

/-- `n` copies of `x`. -/
def xs (n : Nat) : String := String.ofList (List.replicate n 'x')

/-- The titles the emulator and its parser set from an OSC 2 of `text`. -/
def setBy (text : String) : String × String :=
  let bytes := ("\x1b]2;" ++ text ++ "\x07").toUTF8.toList
  (((Vt.init 1 1).feed bytes).windowTitle, ((Parser.of (Vt.init 1 1)).feed bytes).windowTitle)

/-- A title longer than an OSC keeps is set cut between glyphs within 2042 bytes, by the emulator
and its parser alike: one whose 2048 kept bytes end within `é` is set without it rather than
dropped, and a flag, or a heart and its VS16, that the cut would part is left out whole. -/
example :
    setBy (xs 2045 ++ "é" ++ xs 100) = (xs 2042, xs 2042) ∧
      setBy (xs 2042 ++ "🇫🇷") = (xs 2042, xs 2042) ∧
      setBy (xs 2038 ++ "🇫🇷" ++ xs 10) = (xs 2038, xs 2038) ∧
      setBy (xs 2039 ++ "❤\uFE0F") = (xs 2039, xs 2039) := by
  native_decide

/-- A title linger writes keeps its glyphs whole: a flag, or a heart and its VS16, that would end
past `maxChars` characters is left out whole. -/
example :
    payload (xs 499 ++ "🇫🇷") = (xs 499).toList ∧
      payload (xs 499 ++ "❤\uFE0F") = (xs 499).toList := by
  native_decide

end Terminal.Title.Tests
