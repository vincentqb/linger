import Lake

open Lake DSL

package linger where leanOptions :=
  #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩, ⟨`warningAsError, true⟩,
    ⟨`linter.extra.unreachableTactic, true⟩, ⟨`linter.redundantVisibility, true⟩,
    ⟨`linter.extra.unnecessarySeqFocus, true⟩]

/-- Puts linger's build, not a package's `Challenge`, first on the search path. -/
require first from "first"

require software_challenge from git
  "https://github.com/vincentqb/lean-software-challenge"@"3d5035043af16034bac2a92a7ccbcb2cee68ffa9"

require exactjson from git
  "https://github.com/vincentqb/exact-json"@"84eaba21320ba94ea2a2486cfbf373883747e689"

require exactjson_rpc from git
  "https://github.com/vincentqb/exact-json"@"84eaba21320ba94ea2a2486cfbf373883747e689"/"rpc"

require fuzzy from "packages/fuzzy"

require input from "packages/input"

require terminal from "packages/terminal"

require os from "packages/os"

/-- One option set, since the libraries overlap. -/
def implementationOptions : Array LeanOption := #[⟨`linter.missingDocs, true⟩]

@[default_target] lean_lib Linger where leanOptions := implementationOptions

/-- The OS boundary's smoke tests. -/
lean_exe lingertest where root := `Linger.Os.Suites.Shim

@[default_target] lean_lib Theorems where
  roots :=
  #[`Theorems.Access, `Theorems.Accounting, `Theorems.Authority, `Theorems.Bounds,
    `Theorems.Coverage, `Theorems.Faults, `Theorems.Formats, `Theorems.Identity,
    `Theorems.Interfaces, `Theorems.Recovery, `Theorems.Signals, `Theorems.Solution,
    `Theorems.Transparency, `Theorems.Views, `Theorems.Witnesses]
  globs :=
  #[.submodules `Theorems, .submodules `Linger.App.Proofs, .submodules `Linger.Display.Proofs,
    .submodules `Linger.Import.Proofs, .submodules `Linger.Os.Proofs,
    .submodules `Linger.Selector.Proofs, .submodules `Linger.Session.Proofs,
    .submodules `Linger.Target.Proofs]
  leanOptions := implementationOptions

lean_lib Tests where
  globs :=
  #[.submodules `Linger.App.Tests, .submodules `Linger.Display.Tests,
    .submodules `Linger.Import.Tests, .submodules `Linger.Selector.Tests,
    .submodules `Linger.Session.Tests, .submodules `Linger.Target.Tests]
  leanOptions := implementationOptions

@[default_target] lean_lib Checks where
  roots := #[`Linger.Session.WorldCode.Checks, `Linger.Target.WorldCode.Checks]
  leanOptions := implementationOptions

lean_lib Verify where

lean_exe suites where root := `Verify.Main

lean_exe checks where root := `Verify.Checks

lean_lib LingerChallenge where
  roots := #[`Challenge]
  leanOptions := #[⟨`warn.sorry, false⟩]

@[default_target] lean_exe linger where root := `Linger.App.WorldCode.Main

/-- Writes `comparator.json`. -/
@[default_target] target statement pkg : Unit := do
  return (← pkg.fetchFacetJob `softwareChallengeStatement).map (fun _ => ())

@[test_driver] script test do
  let root ← getRootPackage
  let child ←
    IO.Process.spawn
        { cmd := "sh", args := #[(root.dir / "scripts" / "verify.sh").toString],
          cwd := some root.dir }
  child.wait

@[lint_driver] script lint do
  let root ← getRootPackage
  let child ←
    IO.Process.spawn
        { cmd := "sh", args := #[(root.dir / "scripts" / "lint.sh").toString],
          cwd := some root.dir }
  child.wait
