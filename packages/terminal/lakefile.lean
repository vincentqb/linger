import Lake

open Lake DSL

package terminal where
  leanOptions :=
  #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩, ⟨`warningAsError, true⟩,
    ⟨`linter.extra.unreachableTactic, true⟩, ⟨`linter.redundantVisibility, true⟩,
    ⟨`linter.extra.unnecessarySeqFocus, true⟩]
  packagesDir := "../../.lake/packages"

require software_challenge from git
  "https://github.com/vincentqb/lean-software-challenge"@"d9dfdba6c0760c386707e153e37e44ef2fc8f05d"

@[default_target] lean_lib Terminal where
  roots :=
  #[`Terminal.Solution, `Terminal.Tests.Fuzz, `Terminal.Tests.Mediation, `Terminal.Tests.Title,
    `Terminal.Tests.ToolkitApi, `Terminal.Tests.Vt, `Terminal.Tests.VtApi]
  globs := #[.submodules `Terminal]

lean_lib TerminalChallenge where
  roots := #[`Challenge]
  leanOptions := #[⟨`warn.sorry, false⟩]

@[default_target] target statement pkg : Unit := do
  return (← pkg.fetchFacetJob `softwareChallengeStatement).map (fun _ => ())
