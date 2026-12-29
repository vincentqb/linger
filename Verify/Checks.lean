module

import Linger.Session.WorldCode.Checks
import Linger.Target.WorldCode.Checks
import SoftwareChallenge.Tests
import Verify.Environment
meta import SoftwareChallenge.Attributes -- shake: keep

public section

def main (args : List String) : IO UInt32 :=
  match args with
  | ["--clock-probe"] => do
    Linger.Session.Checks.clockProbe
    return 0
  | ["--children-piped", dir] => do
    Linger.Session.Checks.childrenPiped dir
    return 0
  | _ => Verify.Harness.onAllowlist SoftwareChallenge.testsMain
