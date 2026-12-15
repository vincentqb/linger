module

public import Os.WorldSpec
import all Linger.App.Proofs.Signals

/-! # The witnesses of the headline theorems' hypotheses

A headline whose hypotheses are about a hole has a witness in `Challenge.lean`, marked
`@[witness headline]`: the existence of inputs that meet them, up to the last that mentions a hole,
so that the headline is not true only because nothing meets its hypotheses. No headline's
hypotheses are about a hole, but three rest on a world claim, and each of those has a witness too,
that some behaviour meets the claim: `environment_exact`, of how a program lists its environment,
`handed_fits`, of what an exec takes, and `stop_heard`, of what a signal pipe's reads hold. Each is
proved here by the behaviour the kills use too; `Theorems.Solution` gathers them for
`./lake comparator`. -/

public section

namespace Linger

theorem environment_exact_applies :
    ∃ listed : List (List UInt8) → List (List UInt8), Os.Env.Lists listed := ⟨id, fun _ _ => rfl⟩

theorem handed_fits_applies :
    ∃ starts : List (List UInt8) → List (List UInt8) → Bool, Os.Exec.Within Os.Exec.argCap starts :=
  ⟨fun _ _ => false, fun _ _ ok => absurd ok Bool.false_ne_true⟩

theorem stop_heard_applies :
    ∃ reads : List UInt8 → List UInt8 → List (List UInt8), Os.Signal.Piped reads :=
  ⟨_, App.Signals.drained_piped⟩

end Linger
