module

/-! # The witnesses of the headline theorems' hypotheses

A headline whose hypotheses are about a hole has a witness in `Challenge.lean`, marked
`@[witness headline]`: the existence of inputs that meet them, up to the last that mentions a hole,
so that the headline is not true only because nothing meets its hypotheses. Each is proved here of
the implementation, by inputs the kills use too; `Theorems.Solution` gathers them for
`./lake comparator`. No headline's hypotheses are about a hole, so this module proves none. -/
