module

public import Terminal.Theorems.Replay -- shake: keep
public import Terminal.Theorems.Parse -- shake: keep
public import Terminal.Theorems.Unfinished -- shake: keep
public import Terminal.Theorems.Output -- shake: keep
public import Terminal.Theorems.Modes -- shake: keep
public import Terminal.Theorems.Stream -- shake: keep
public import Terminal.Theorems.Mediation -- shake: keep
public import Terminal.Theorems.Parser -- shake: keep
public import Terminal.Theorems.Cached -- shake: keep
public import Terminal.Theorems.Updates -- shake: keep
public import Terminal.Theorems.Witnesses -- shake: keep

/-! # Proofs of the toolkit's headline theorems and their kills

`Challenge.lean` states these theorems in nine parts, with the witnesses of the headlines
whose hypotheses are about a hole, and each part's module under `Terminal.Theorems` proves its
own, as `Terminal.Theorems.Witnesses` proves the witnesses; `lake comparator` checks that this
module, with the parts it imports, proves exactly those statements. -/
