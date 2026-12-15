module

import Linger.Session.CoreCode.Start
meta import Linger.Session.CoreCode.Start

/-! # Start fixtures — the environment a command hands its daemon, and its program's, evaluated

A command hands the daemon it begins its environment's entries in the bytes
`Start.handEnvironment` writes, and the daemon reads them back with `Start.takeEnvironment`; these
evaluate the two on concrete entries, a value that holds `=`, an empty one, an entry with no `=`,
one with nothing before it and one that is not UTF-8 among them, and on bytes no command writes,
which read as none. They evaluate `Start.programEnv` too, the environment a session's program
starts with, and `Start.readVar`, how a daemon reads a variable that names a path. `native_decide`
is allowed here (it is banned only in `Theorems/`).
-/

namespace Linger.Session.Start.Tests

def entries : List (List UInt8) :=
  ["PATH=/usr/bin:/bin".toUTF8.toList, "EQ=a=b=c".toUTF8.toList, "EMPTY=".toUTF8.toList,
    "UTF=é→✓".toUTF8.toList, "BARE".toUTF8.toList, "=1".toUTF8.toList, [65, 61, 0xFF, 0xFE],
    "PATH=/x".toUTF8.toList]

/-- The bytes read back as the entries, in their order, a name twice included. -/
example : takeEnvironment (handEnvironment entries) = some entries := by native_decide

/-- No entry is an environment too. -/
example : takeEnvironment (handEnvironment []) = some [] := by native_decide

/-- The bytes are the header, which counts the entries, and then each entry, each ended by NUL. -/
example :
    (handEnvironment ["A=1".toUTF8.toList]).data = "linger-env 1 1\x00A=1\x00".toUTF8.data := by
  native_decide

/-- Bytes cut short, as a command that ended before it had handed them all leaves them, read as
none: without the last NUL, and without the last entry. -/
example :
    takeEnvironment ((handEnvironment entries).extract 0 ((handEnvironment entries).size - 1)) =
      none := by
  native_decide

example : takeEnvironment "linger-env 1 2\x00A=1\x00".toUTF8 = none := by native_decide

/-- Bytes without the header read as none: nothing at all, and an entry alone. -/
example : takeEnvironment ByteArray.empty = none := by native_decide

example : takeEnvironment "A=1\x00".toUTF8 = none := by native_decide

/-- A session's program starts with the command's entries but linger's own and those of the
variables the session sets, in order, byte for byte, then the session's. -/
example :
    programEnv "9" "id" "/n"
        ("LINGER_DIR=/d".toUTF8.toList ::
          "TERM=dumb".toUTF8.toList :: "TERMINFO=/t".toUTF8.toList :: entries) =
      "TERMINFO=/t".toUTF8.toList :: entries ++
        ["LINGER_SESSION=id".toUTF8.toList, "TERM=xterm-256color".toUTF8.toList,
          "COLORTERM=truecolor".toUTF8.toList, "TERM_PROGRAM=linger".toUTF8.toList,
          "TERM_PROGRAM_VERSION=9".toUTF8.toList, "NOTIFY_SOCKET=/n".toUTF8.toList] := by
  native_decide

/-- A daemon reads a variable that names a path of the first entry that sets it, as `getenv` finds
it, its value after the first `=`: as the text it is, an empty one included, as unset where no
entry sets it, a bare name setting none, and as unreadable where its bytes are not UTF-8. -/
example :
    [readVar entries "PATH", readVar entries "EQ", readVar entries "EMPTY", readVar entries "UTF",
        readVar entries "BARE", readVar entries "A", readVar entries "HOME"] =
      [.text "/usr/bin:/bin", .text "a=b=c", .text "", .text "é→✓", .unset, .unreadable,
        .unset] := by
  native_decide

end Linger.Session.Start.Tests
