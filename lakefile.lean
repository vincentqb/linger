import Lake

open Lake DSL

package linger where leanOptions :=
  #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩, ⟨`warningAsError, true⟩,
    ⟨`linter.extra.unreachableTactic, true⟩, ⟨`linter.redundantVisibility, true⟩,
    ⟨`linter.extra.unnecessarySeqFocus, true⟩]

/-- Linger's own build, required first so that it comes first on the search path: a workspace
looks for a module in its packages' builds, the first required last, and in its own build last of
all. Every package under `packages/` names its challenge `Challenge`, as linger does, so once a
package has been built on its own, its challenge would otherwise stand in for linger's. This
package declares nothing, and its build directory is linger's. -/
require first from "first"

require software_challenge from git
  "https://github.com/vincentqb/lean-software-challenge"@"3d5035043af16034bac2a92a7ccbcb2cee68ffa9"

/-- ExactJSON, exact and strictly typed JSON with its own challenge: every JSON text linger reads,
`serve`'s lines, a host's replies and `ls --porcelain`, is read as any RFC 8259 text, every one it
writes is canonical, and its typed values go through ExactJSON's codecs. -/
require exactjson from git
  "https://github.com/vincentqb/exact-json"@"84eaba21320ba94ea2a2486cfbf373883747e689"

/-- ExactJSON's JSON-RPC 2.0, at ExactJSON's commit, whose own requirement of ExactJSON is this one:
`serve` answers a line as its `respond` does, with its envelope, its ids and its errors. -/
require exactjson_rpc from git
  "https://github.com/vincentqb/exact-json"@"84eaba21320ba94ea2a2486cfbf373883747e689"/"rpc"

/-- The fuzzy matcher, a package of its own with its own challenge. -/
require fuzzy from "packages/fuzzy"

/-- The terminal key decoder, a package of its own with its own challenge. -/
require input from "packages/input"

/-- The VT toolkit: the emulator, renderer, streaming replay, child-facing mediation and safe
title emission, a package of its own with its own challenge. -/
require terminal from "packages/terminal"

/-- The OS boundary: the foreign declarations, the C shim they bind, the checked wrappers
callers use and the bounded wait, a package of its own with its own challenge. -/
require os from "packages/os"

/-- Options for every library but `Verify`: Lake builds a module with the options of one library
that contains it, and these libraries overlap, so they share a single set. With the package's
`warningAsError`, a public declaration without a docstring fails the build. -/
def implementationOptions : Array LeanOption := #[⟨`linter.missingDocs, true⟩]

/-- The session library, with no external Lean dependencies. -/
@[default_target] lean_lib Linger where leanOptions := implementationOptions

/-- IO smoke tests for the OS boundary: `./lake exe lingertest`. -/
lean_exe lingertest where root := `Linger.Os.Suites.Shim

/-- Proofs have their own import and verification graph: every module under `Theorems/` and
under a component's `Proofs/` is built. Lean erases proofs regardless of file placement. -/
@[default_target] lean_lib Theorems where
  roots :=
  #[`Theorems.Accountability, `Theorems.Authority, `Theorems.Bounded, `Theorems.CleanTerminal,
    `Theorems.Coverage, `Theorems.Events, `Theorems.Exactness, `Theorems.Faults, `Theorems.Identity,
    `Theorems.Recovery, `Theorems.Solution, `Theorems.Status, `Theorems.Transparency,
    `Theorems.Witnesses]
  globs :=
  #[.submodules `Theorems, .submodules `Linger.App.Proofs, .submodules `Linger.Display.Proofs,
    .submodules `Linger.Import.Proofs, .submodules `Linger.Os.Proofs,
    .submodules `Linger.Selector.Proofs, .submodules `Linger.Session.Proofs,
    .submodules `Linger.Target.Proofs]
  leanOptions := implementationOptions

/-- Unit tests checked at elaboration time: every module under a component's `Tests/` is
built. -/
lean_lib Tests where
  globs :=
  #[.submodules `Linger.App.Tests, .submodules `Linger.Display.Tests,
    .submodules `Linger.Import.Tests, .submodules `Linger.Selector.Tests,
    .submodules `Linger.Session.Tests, .submodules `Linger.Target.Tests]
  leanOptions := implementationOptions

/-- The checks of linger's world claims, which no program module imports: built by default, and
run by `checks`, whose `main` is the challenge library's `SoftwareChallenge.testsMain`. -/
@[default_target] lean_lib Checks where
  roots := #[`Linger.Session.WorldCode.Checks, `Linger.Target.WorldCode.Checks]
  leanOptions := implementationOptions

/-- Executable suites: `./lake exe suites <suite>`. -/
lean_lib Verify where

lean_exe suites where root := `Verify.Main

/-- The checks of linger's world claims, run against this host: `./lake exe checks`. -/
lean_exe checks where root := `Verify.Checks

/-- The headline theorems and their kills, stated with `sorry`. The build writes
`comparator.json` from them, and `./lake comparator` builds this library and checks that
`Theorems.Solution` proves the same statements. -/
lean_lib Challenge where leanOptions := #[⟨`warn.sorry, false⟩]

@[default_target] lean_exe linger where root := `Linger.App.WorldCode.Main

/-- The Lean Software Challenge's statement step: it checks that every headline of `Challenge.lean`
has its kill, and its witness where a hypothesis is about a hole, and writes `comparator.json`. -/
@[default_target] target statement pkg : Unit := do
  return (← pkg.fetchFacetJob `softwareChallengeStatement).map (fun _ => ())

/-- Build and run the complete verifier, including live pty suites. -/
@[test_driver] script test do
  let root ← getRootPackage
  let child ←
    IO.Process.spawn
        { cmd := "sh", args := #[(root.dir / "scripts" / "verify.sh").toString],
          cwd := some root.dir }
  child.wait

/-- Run the checks shared with pre-commit and full verification. -/
@[lint_driver] script lint do
  let root ← getRootPackage
  let child ←
    IO.Process.spawn
        { cmd := "sh", args := #[(root.dir / "scripts" / "lint.sh").toString],
          cwd := some root.dir }
  child.wait
