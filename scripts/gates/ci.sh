ci_yml='.github/workflows/ci.yml'
grep -qE '(^|[^[:alnum:]_])sh[[:space:]]+scripts/ci-runners[.]sh' "$ci_yml" \
  || fail "$ci_yml: the runner decision is not a call to scripts/ci-runners.sh — Verify/Ci.lean would then be testing a script CI does not use"
[ -n "$(git ls-files -- scripts/ci-runners.sh)" ] \
  || fail "scripts/ci-runners.sh is not tracked — the workflow calls it, so a local-only copy passes here and fails in CI"
grep -qE '^ *os: [$][{][{] fromJSON[(]needs[.]gates[.]outputs[.]os[)] [}][}]$' "$ci_yml" \
  || fail "$ci_yml: the verify matrix must use the tested runner decision through needs.gates.outputs.os"
awk '
  /^[.]\/lake --rehash --wfail build / { build = NR }
  /^[.]\/lake lint / { lint = NR }
  END { exit !(build && lint > build) }
' scripts/verify.sh \
  || fail "scripts/verify.sh: the complete --rehash --wfail build exercised by Verify.Ci must precede the shared Lake lint driver"
[ -n "$(git ls-files -- scripts/ci-inputs.sh)" ] \
  || fail "scripts/ci-inputs.sh is not tracked"
[ "$(grep -cF 'key="$(sh scripts/ci-inputs.sh)"' "$ci_yml")" -eq 2 ] \
  || fail "$ci_yml: lookup and receipt must both use the tested verification key"
awk '
  /uses: actions\/cache\/restore@/ { receipt = 1; next }
  receipt && /^[[:space:]]+- name:/ { receipt = 0 }
  receipt && /restore-keys:/ { exit 1 }
  receipt && /key: passed-v1-/ { exact++ }
  /^[[:space:]]+run: [.]\/lake test$/ { full = NR }
  /^[[:space:]]+id: receipt$/ { record = NR }
  /uses: actions\/cache\/save@/ { save = NR }
  END { if (!(exact == 1 && full && record > full && save > record)) exit 1 }
' "$ci_yml" \
  || fail "$ci_yml: completed verification needs an exact receipt, saved only after the full verifier"
grep -qF "if: success() && runner.os == 'Linux'" "$ci_yml" \
  || fail "$ci_yml: record verification only after success"
grep -qF "if: success() && steps.receipt.outputs.key != ''" "$ci_yml" \
  || fail "$ci_yml: only a successful receipt may be saved"
grep -qF "if: needs.gates.outputs.verified != 'true'" "$ci_yml" \
  || fail "$ci_yml: only a completed verification may replace the full verifier"
grep -qF "needs.gates.outputs.os != '[]'" "$ci_yml" \
  || fail "$ci_yml: the verify job must skip a run with no runners"
awk '
  /if: steps.verified.outputs.cache-hit == .true./ { reuse = 1 }
  reuse && /^[[:space:]]+sh scripts\/gates[.]sh$/ { checked = 1 }
  END { exit !checked }
' "$ci_yml" \
  || fail "$ci_yml: reused verification must still run current source gates"
grep -qE '^[[:space:]]+run: sh scripts/hygiene[.]sh$' "$ci_yml" \
  || fail "$ci_yml: source hygiene must use the shared native checks"
grep -qE '^[[:space:]]+entry: sh scripts/lint[.]sh$' .pre-commit-config.yaml \
  || fail ".pre-commit-config.yaml: run the shared lint script exercised by Verify.Hygiene"
awk '/^say "[0-9]+[.] live suites / { live=1 }
  live && /^[.]\/[.]lake\/build\/bin\/suites --suites[[:space:]]/ { found=1 }
  END { exit !found }' scripts/verify.sh \
  || fail "scripts/verify.sh: run live suites through the tested --suites entry point"
grep -qE '^ +- cron:' "$ci_yml" \
  || fail "$ci_yml: no schedule — the monthly cron is when CI runs at all"
grep -q 'workflow_dispatch' "$ci_yml" \
  || fail "$ci_yml: no workflow_dispatch — a commit touching packages/os/c/shim.c needs a way to ask for macOS without waiting for the monthly run"
