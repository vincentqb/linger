import Lake

open Lake DSL

package input where
  leanOptions :=
  #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩, ⟨`warningAsError, true⟩,
    ⟨`linter.extra.unreachableTactic, true⟩, ⟨`linter.redundantVisibility, true⟩,
    ⟨`linter.extra.unnecessarySeqFocus, true⟩]
  packagesDir := "../../.lake/packages"

require software_challenge from git
  "https://github.com/vincentqb/lean-software-challenge"@"d9dfdba6c0760c386707e153e37e44ef2fc8f05d"

@[default_target] lean_lib Input where
  roots := #[`Input.Solution, `Input.Tests, `Input.Tests.Api]
  globs := #[.submodules `Input]

lean_lib InputChallenge where
  roots := #[`Challenge]
  leanOptions := #[⟨`warn.sorry, false⟩]

@[default_target] target statement pkg : Unit := do
  return (← pkg.fetchFacetJob `softwareChallengeStatement).map (fun _ => ())
