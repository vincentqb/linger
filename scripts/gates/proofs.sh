# The proofs, read from the tree: linger's `Theorems/` and each component's `Proofs/`, and each
# package's `Proofs` and `Solution`. Deliberate word splitting below: no tracked path in this tree
# has a space. Pure code's own rules, no IO, initializer or tracing, and its imports, are the
# roles' gates below; that what a hole computes through is pure and that every target is proved
# with only the standard axioms are the challenge library's lint and comparator.
proof_paths="$(git ls-files -- 'Theorems/*.lean' 'Linger/*/Proofs/*.lean' \
  'packages/*/*/Proofs.lean' 'packages/*/*/Proofs/*.lean' 'packages/*/*/Solution.lean')"
[ -n "$proof_paths" ] || fail "no proof modules found"

# Termination is proved everywhere, never asserted with the keyword: the library allows
# `partial` in WorldCode and tooling, and this tree nowhere.
! code_grep '(^|[^[:alnum:]_])partial def([^[:alnum:]_]|$)' '*.lean' \
  || fail "partial def: use structural or well-founded recursion, or a do-block loop"
# Options come only from lakefile.lean, whose declarations are pinned below, and from
# scripts/verify.sh's flags: an option set in a file overrides both, and options such as
# `debug.skipKernelTC`, `warningAsError`, `autoImplicit` or a raised `maxHeartbeats` or
# `synthInstance.maxHeartbeats` weaken a check instead of meeting it.
! code_grep '(^|[^[:alnum:]_])set_option([^[:alnum:]_]|$)' '*.lean' \
  || fail "set_option in a Lean file: options belong in lakefile.lean, and a raised limit means restructuring"
# Proofs add no axioms and run no native code: outside the elaboration-time unit tests, whose
# examples declare nothing, no module declares an axiom or decides by native evaluation, so every
# lemma, whether or not a headline's proof reaches it and the comparator replays it, uses only the
# standard axioms. A world claim is a hypothesis the headlines that rest on it take, never an axiom.
! code_grep '^[[:space:]]*((private|public)[[:space:]]+)?axiom[[:space:]]+[^[:space:]]+[[:space:]]*:|(^|[^[:alnum:]_])(native_decide|bv_decide)([^[:alnum:]_]|$)|decide[[:space:]]+[+]native' \
    '*.lean' ':!*/Tests/*' ':!*/Tests.lean' \
  || fail "an axiom or native evaluation outside the unit tests: prove it with the standard axioms"
# Fuel makes a recursion total by cutting it off, so the claims hold of a truncation.
! code_grep '[(]fuel[[:space:]]*:' '*.lean' \
  || fail "a fuel parameter: recurse on the data or a decreasing measure"
# A predicate preserved by each step is preserved by the fold: one `invariant_foldl`.
# shellcheck disable=SC2086
! code_grep '[(][a-z][A-Za-z0-9]*_foldl f hf as [(]f v a[)][)][.]trans [(]hf v a[)]' $proof_paths \
  || fail "hand-rolled fold-preservation lemma: derive it from invariant_foldl"
# The build proves both fuzz claims; this keeps them in place at their full ranges.
for c in '^example : failing 400 = [[][]] := by native_decide$' \
         '^example : failingDeep 150 = [[][]] := by native_decide$'; do
  code_grep "$c" packages/terminal/Terminal/Tests/Fuzz.lean >/dev/null || fail "fuzz claim weakened or disabled: $c"
done
# A CSI count reaches 65535, so every repeat it drives goes through Vt.repeatAtMost, which
# clamps it by the screen (repeatAtMost_eq_repeat). A loop counting `a1`, an `arg` or a
# stage's count `n` itself lets one CSI 65535 S fill the history ring with blank rows.
csi_loop='(List[.]range|Array[.]range|Nat[.]fold|Nat[.]repeat[[:space:]]+[[:alnum:]_.]+)[[:space:]]+'
csi_count='([(][^)]*[^[:alnum:]_.]|[(])?(a1|n)([^[:alnum:]_]|$)|[(][^)]*[.]arg([^[:alnum:]_]|$)'
! code_grep "$csi_loop($csi_count)" packages/terminal/Terminal/CoreCode/Vt.lean \
  || fail "a loop counts a CSI parameter directly: route it through Vt.repeatAtMost, which clamps it by the screen"
# ECH's span is the one other loop a count sizes. Its clamp to the screen's width shows in
# no result, since cells past the row are skipped either way, so this pins it at the call;
# without it one CSI 65535 X runs 65535 iterations.
code_grep '^[[:space:]]+v[.]eraseRowSpan v[.]cursor[.]y v[.]cursor[.]x [(]min [(]v[.]cursor[.]x [+] n[)] v[.]cols[)]$' \
  packages/terminal/Terminal/CoreCode/Vt.lean >/dev/null || fail "ECH lost its clamp: its span must end at min (v.cursor.x + n) v.cols"
