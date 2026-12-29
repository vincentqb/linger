module

import Linger.Session.CoreCode.Start
meta import Linger.Session.CoreCode.Start

namespace Linger.Session.Start.Tests

def entries : List (List UInt8) :=
  ["PATH=/usr/bin:/bin".toUTF8.toList, "EQ=a=b=c".toUTF8.toList, "EMPTY=".toUTF8.toList,
    "UTF=é→✓".toUTF8.toList, "BARE".toUTF8.toList, "=1".toUTF8.toList, [65, 61, 0xFF, 0xFE],
    "PATH=/x".toUTF8.toList]

example : takeEnvironment (handEnvironment entries) = some entries := by native_decide

example : takeEnvironment (handEnvironment []) = some [] := by native_decide

example :
    (handEnvironment ["A=1".toUTF8.toList]).data = "linger-env 1 1\x00A=1\x00".toUTF8.data := by
  native_decide

example :
    takeEnvironment ((handEnvironment entries).extract 0 ((handEnvironment entries).size - 1)) =
      none := by
  native_decide

example : takeEnvironment "linger-env 1 2\x00A=1\x00".toUTF8 = none := by native_decide

example : takeEnvironment ByteArray.empty = none := by native_decide

example : takeEnvironment "A=1\x00".toUTF8 = none := by native_decide

example :
    programEnv "9" "id" "/n"
        ("LINGER_DIR=/d".toUTF8.toList ::
          "TERM=dumb".toUTF8.toList :: "TERMINFO=/t".toUTF8.toList :: entries) =
      "TERMINFO=/t".toUTF8.toList :: entries ++
        ["LINGER_SESSION=id".toUTF8.toList, "TERM=xterm-256color".toUTF8.toList,
          "COLORTERM=truecolor".toUTF8.toList, "TERM_PROGRAM=linger".toUTF8.toList,
          "TERM_PROGRAM_VERSION=9".toUTF8.toList, "NOTIFY_SOCKET=/n".toUTF8.toList] := by
  native_decide

example :
    [readVar entries "PATH", readVar entries "EQ", readVar entries "EMPTY", readVar entries "UTF",
        readVar entries "BARE", readVar entries "A", readVar entries "HOME"] =
      [.text "/usr/bin:/bin", .text "a=b=c", .text "", .text "é→✓", .unset, .unreadable,
        .unset] := by
  native_decide

end Linger.Session.Start.Tests
