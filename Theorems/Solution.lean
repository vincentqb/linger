module

public import Theorems.Transparency -- shake: keep
public import Theorems.Authority -- shake: keep
public import Theorems.Access -- shake: keep
public import Theorems.Interfaces -- shake: keep
public import Theorems.Formats -- shake: keep
public import Theorems.Identity -- shake: keep
public import Theorems.Accounting -- shake: keep
public import Theorems.Bounds -- shake: keep
public import Theorems.Workers -- shake: keep
public import Theorems.Laws -- shake: keep
public import Theorems.Recovery -- shake: keep
public import Theorems.Signals -- shake: keep
public import Theorems.Faults -- shake: keep
public import Theorems.Views -- shake: keep
public import Theorems.Witnesses -- shake: keep

/-! # Proofs of the headline theorems and their kills

`Challenge.lean` states these theorems in twelve parts, with the witnesses of the headlines whose
hypotheses are about a hole and of some that rest on a world claim, and each part's modules prove
its own, as `Theorems.Witnesses` proves the witnesses; `./lake comparator` checks that this module,
with the parts it imports, proves exactly those statements. -/
