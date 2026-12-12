module

import Linger.Session.WorldCode.Checks
import Linger.Target.WorldCode.Checks
import SoftwareChallenge.Tests
meta import SoftwareChallenge.Attributes -- shake: keep

public section

/-! # Verify.Checks — the checks of linger's world claims

Runs every check of linger's world claims, the tests that `Linger.Session.WorldCode.Checks` and
`Linger.Target.WorldCode.Checks` mark `@[tests claim]`, as the challenge library's
`SoftwareChallenge.testsMain` runs them: each with its place, its name and its claim, and how many
passed, exiting 1 when one failed. `scripts/verify.sh` runs it. With `--clock-probe` alone it runs
no check and prints what it reads of the clock (`Linger.Session.Checks.clockProbe`), as the
process of its own that the check of `Clock.Shared` starts. -/

/-- Run every check of linger's world claims, or, with `--clock-probe` alone, print what this
process reads of the clock, for the check that starts it. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | ["--clock-probe"] => do
    Linger.Session.Checks.clockProbe
    return 0
  | _ => SoftwareChallenge.testsMain
