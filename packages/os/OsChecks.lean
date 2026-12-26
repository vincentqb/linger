module

import Os.WorldCode.Checks
import SoftwareChallenge.Tests
meta import SoftwareChallenge.Attributes -- shake: keep

public section

/-! # OsChecks — the checks of the OS boundary's world claims

Runs every check of the boundary's world claims, the tests that `Os.WorldCode.Checks` marks
`@[tests claim]`, as the challenge library's `SoftwareChallenge.testsMain` runs them: each with
its place, its name and its claim, and how many passed, exiting 1 when one failed. It is the
package's test driver, so `lake test` runs it. Its checks start it again as the program they
observe: `--environ OUT` lists its environment to `OUT` (`Os.Checks.environHelper`),
`--piped DIR` reads its signal pipe (`Os.Checks.pipedHelper`), `--piped-exec DIR` makes one
and execs it as `--piped-adopted DIR R W`, which adopts it (`Os.Checks.pipedExec`,
`Os.Checks.pipedAdopted`), and `--channel FD OUT` fills a socket and kills itself
(`Os.Checks.channelHelper`). -/

/-- Run every check of the boundary's world claims, or, with the words a check starts it with,
the program that check observes. -/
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
  | ["--piped-adopted", dir, r, w] =>
    match r.toNat?, w.toNat? with
    | some r, some w =>
      Os.Checks.pipedAdopted dir r.toUInt32 w.toUInt32
      return 0
    | _, _ =>
      return 2
  | _ =>
    SoftwareChallenge.testsMain
