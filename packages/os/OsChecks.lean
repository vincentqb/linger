module

import Os.WorldCode.Checks
import SoftwareChallenge.Tests
meta import SoftwareChallenge.Attributes -- shake: keep

public section

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--environ", out] =>
    Os.Checks.environHelper out
    return 0
  | ["--piped", dir] =>
    Os.Checks.pipedHelper dir
    return 0
  | ["--channel", fd, out] =>
    match fd.toNat? with
    | some fd =>
      Os.Checks.channelHelper fd.toUInt32 out
      return 0
    | none =>
      return 2
  | ["--piped-exec", dir] =>
    Os.Checks.pipedExec dir
    return 0
  | ["--piped-held", dir] =>
    Os.Checks.pipedHeld dir
    return 0
  | _ =>
    SoftwareChallenge.testsMain
