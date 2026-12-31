import Lake

open Lake DSL

package linger where leanOptions :=
  #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩, ⟨`warningAsError, true⟩,
    ⟨`linter.extra.unreachableTactic, true⟩, ⟨`linter.redundantVisibility, true⟩,
    ⟨`linter.extra.unnecessarySeqFocus, true⟩]

require first from "first"

require software_challenge from git
  "https://github.com/vincentqb/lean-software-challenge"@"d9dfdba6c0760c386707e153e37e44ef2fc8f05d"

require exactjson from git
  "https://github.com/vincentqb/exact-json"@"dbd5a9ed6140e48479681baa08b7e425857e3d43"

require leeway from git
  "https://github.com/vincentqb/leeway"@"c6b7ad966f66f638fa345deb2e748b943f976792"

require input from "packages/input"

require terminal from "packages/terminal"

require os from "packages/os"

@[default_target] lean_lib Linger

lean_exe lingertest where root := `Linger.Os.Suites.Shim

@[default_target] lean_lib Theorems where
  roots :=
  #[`Theorems.Access, `Theorems.Accounting, `Theorems.Authority, `Theorems.Bounds,
    `Theorems.Coverage, `Theorems.Faults, `Theorems.Formats, `Theorems.Identity,
    `Theorems.Interfaces, `Theorems.Laws, `Theorems.Recovery, `Theorems.Signals, `Theorems.Solution,
    `Theorems.Transparency, `Theorems.Views, `Theorems.Witnesses, `Theorems.Workers]
  globs :=
  #[.submodules `Theorems, .submodules `Linger.App.Proofs, .submodules `Linger.Display.Proofs,
    .submodules `Linger.Import.Proofs, .submodules `Linger.Os.Proofs,
    .submodules `Linger.Selector.Proofs, .submodules `Linger.Session.Proofs,
    .submodules `Linger.Target.Proofs]

lean_lib Tests where globs :=
  #[.submodules `Linger.App.Tests, .submodules `Linger.Display.Tests,
    .submodules `Linger.Import.Tests, .submodules `Linger.Selector.Tests,
    .submodules `Linger.Session.Tests, .submodules `Linger.Target.Tests]

@[default_target] lean_lib Checks where roots :=
  #[`Linger.Session.WorldCode.Checks, `Linger.Target.WorldCode.Checks]

lean_lib Verify where

lean_exe suites where root := `Verify.Main

lean_exe checks where root := `Verify.Checks

lean_lib LingerChallenge where
  roots := #[`Challenge]
  leanOptions := #[⟨`warn.sorry, false⟩]

@[default_target] lean_exe linger where root := `Linger.App.WorldCode.Main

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
