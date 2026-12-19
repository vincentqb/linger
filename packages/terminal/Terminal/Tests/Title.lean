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

end Terminal.Title.Tests
