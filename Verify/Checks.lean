module

import Linger.Session.WorldCode.Checks
import Linger.Target.WorldCode.Checks
import SoftwareChallenge.Tests
import Verify.Environment
meta import SoftwareChallenge.Attributes -- shake: keep

public section

/-! # Verify.Checks — the checks of linger's world claims

Runs every check of linger's world claims, the tests that `Linger.Session.WorldCode.Checks` and
`Linger.Target.WorldCode.Checks` mark `@[tests claim]`, as the challenge library's
`SoftwareChallenge.testsMain` runs them: each with its place, its name and its claim, and how many
passed, exiting 1 when one failed, on the environment every verification executable runs on, the
allowlist and the scratch settings of `Verify.Harness.onAllowlist`, so that no check reaches the
developer's home, sessions or tmux server. `scripts/verify.sh` runs it. With `--clock-probe` alone
it runs no check and prints what it reads of the clock (`Linger.Session.Checks.clockProbe`), as
the process of its own that the check of `Clock.Shared` starts; with `--holder DIR` it holds what
a session's daemon holds in `DIR` (`Linger.Session.Checks.holder`), as the process of its own
that the checks of what a takeover rests on start. Each probe runs on the environment its check
gives it. -/

/-- Run every check of linger's world claims, on the environment `Verify.Harness.onAllowlist` gives
this process; with `--clock-probe` alone, print what this process reads of the clock, and with
`--holder DIR`, hold what a daemon holds in `DIR`, for the checks that start it. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | ["--clock-probe"] => do
    Linger.Session.Checks.clockProbe
    return 0
  | ["--holder", dir] => do
    Linger.Session.Checks.holder dir
    return 0
  | _ => Verify.Harness.onAllowlist SoftwareChallenge.testsMain
