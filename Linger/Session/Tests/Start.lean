module

import Linger.Session.CoreCode.Start
meta import Linger.Session.CoreCode.Start

/-! # Start fixtures — the environment a command hands its daemon, evaluated

A command hands the daemon it begins its environment in the bytes `Start.handEnvironment` writes,
and the daemon reads them back with `Start.takeEnvironment`; these evaluate the two on concrete
variables, a value that holds `=` and an empty one among them, and on bytes no command writes,
which read as none. They evaluate `Start.fromCommand` too, on a daemon whose shell changed its
environment. `native_decide` is allowed here (it is banned only in `Theorems/`).
-/

namespace Linger.Session.Start.Tests

def vars : List (String × String) :=
  [("PATH", "/usr/bin:/bin"), ("EQ", "a=b=c"), ("EMPTY", ""), ("UTF", "é→✓"), ("PATH", "/x")]

/-- The bytes read back as the variables, in their order, a name twice included. -/
example : takeEnvironment (handEnvironment vars) = some vars := by native_decide

/-- No variable is an environment too. -/
example : takeEnvironment (handEnvironment []) = some [] := by native_decide

/-- The bytes are the header, which counts the variables, and then each variable, each ended by
NUL. -/
example : (handEnvironment [("A", "1")]).data = "linger-env 1 1\x00A=1\x00".toUTF8.data := by
  native_decide

/-- Bytes cut short, as a command that ended before it had handed them all leaves them, read as
none: without the last NUL, and without the last variable. -/
example :
    takeEnvironment ((handEnvironment vars).extract 0 ((handEnvironment vars).size - 1)) =
      none := by
  native_decide

example : takeEnvironment "linger-env 1 2\x00A=1\x00".toUTF8 = none := by native_decide

/-- Bytes without the header read as none: nothing at all, and a variable alone. -/
example : takeEnvironment ByteArray.empty = none := by native_decide

example : takeEnvironment "A=1\x00".toUTF8 = none := by native_decide

/-- A part without `=`, or with an empty name, reads as none. -/
example : takeEnvironment "linger-env 1 1\x00A\x00".toUTF8 = none := by native_decide

example : takeEnvironment "linger-env 1 1\x00=1\x00".toUTF8 = none := by native_decide

/-- Bytes that are no UTF-8 read as none. -/
example : takeEnvironment ("linger-env 1 1\x00A=".toUTF8 ++ ByteArray.mk #[0xFF, 0]) = none := by
  native_decide

/-- Of a daemon whose shell added `SHLVL`, set `PWD` and dropped `OLDPWD`, a start unsets what the
command's environment lacks, sets what it holds otherwise, and leaves the rest as the daemon has
it. -/
example :
    fromCommand [("PATH", "/bin"), ("SHLVL", "0"), ("PWD", "/tmp")]
        [("PATH", "/bin"), ("PWD", "/home/u"), ("OLDPWD", "/srv")] =
      [("SHLVL", none), ("PWD", some "/home/u"), ("OLDPWD", some "/srv")] := by
  native_decide

end Linger.Session.Start.Tests
