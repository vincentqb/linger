import Lake

open Lake DSL

package fuzzy where
  leanOptions :=
  #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩, ⟨`warningAsError, true⟩,
    ⟨`linter.extra.unreachableTactic, true⟩, ⟨`linter.redundantVisibility, true⟩,
    ⟨`linter.extra.unnecessarySeqFocus, true⟩]
  packagesDir := "../../.lake/packages"

require software_challenge from git
  "https://github.com/vincentqb/lean-software-challenge"@"d9dfdba6c0760c386707e153e37e44ef2fc8f05d"

@[default_target] lean_lib Fuzzy where
  roots := #[`Fuzzy.Solution, `Fuzzy.Tests, `Fuzzy.Tests.Api]
  globs := #[.submodules `Fuzzy]

lean_lib FuzzyChallenge where
  roots := #[`Challenge]
  leanOptions := #[⟨`warn.sorry, false⟩]

@[default_target] target statement pkg : Unit := do
  return (← pkg.fetchFacetJob `softwareChallengeStatement).map (fun _ => ())
