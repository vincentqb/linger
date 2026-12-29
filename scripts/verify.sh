#!/bin/sh
set -e
cd "$(dirname "$0")/.."

verifier_phase=''
finish_phase() {
  [ -n "$verifier_phase" ] || return 0
  verifier_elapsed=$(( $(date +%s) - verifier_started ))
  [ "${GITHUB_ACTIONS-}" != true ] || printf '::endgroup::\n'
  printf '  %s: OK (%ss)\n' "$verifier_phase" "$verifier_elapsed"
  if [ -n "${GITHUB_STEP_SUMMARY-}" ]; then
    printf '| %s | %s s |\n' "$verifier_phase" "$verifier_elapsed" >> "$GITHUB_STEP_SUMMARY"
  fi
}
say() {
  finish_phase
  verifier_phase=$1
  verifier_started=$(date +%s)
  if [ "${GITHUB_ACTIONS-}" = true ]; then
    printf '::group::%s\n' "$1"
  else
    printf '\n=== %s ===\n' "$1"
  fi
}
fail() {
  [ "${GITHUB_ACTIONS-}" != true ] || printf '::endgroup::\n'
  printf 'VERIFY FAIL: %s\n' "$1" >&2
  exit 1
}
if [ -n "${GITHUB_STEP_SUMMARY-}" ]; then
  printf '| Verification phase | Elapsed |\n| --- | ---: |\n' >> "$GITHUB_STEP_SUMMARY"
fi

sigint=0
sh -c 'trap "exit 9" INT; kill -s INT $$; exit 7' > /dev/null 2>&1 || sigint=$?
if [ "$sigint" -ne 9 ]; then
  printf 'SIGINT is blocked or ignored in this process, and every descendant inherits it.\n' >&2
  if [ -r /proc/self/status ]; then
    grep -E '^Sig(Blk|Ign):' /proc/self/status >&2 || true
  fi
  printf 'A process a suite starts itself would inherit it, and a check would then fail\n' >&2
  printf 'for a reason that is not linger. Run this script in the FOREGROUND: a job\n' >&2
  printf 'started with & in a shell without job control gets SIGINT and SIGQUIT disabled,\n' >&2
  printf 'and that survives execve. setsid and nohup are fine alone; the & is what does it.\n' >&2
  fail "SIGINT is not deliverable (probe exited $sigint, want 9) — run in the foreground, not with '&'"
fi
logs="$(mktemp -d "${TMPDIR:-/tmp}/linger-verify.XXXXXX")"
export LINGER_LOG_DIR="$logs"

say "1. build (program + theorems + tests + checks + statement)"
./lake --rehash --wfail build Linger \
    Theorems Tests Checks linger lingertest suites checks statement > "$logs/build.log" 2>&1 \
  || { tail -30 "$logs/build.log"; fail "build (see $logs/build.log)"; }
if grep -qE '^(warning|error)' "$logs/build.log"; then
  grep -E '^(warning|error)' "$logs/build.log"
  fail "build is not warning-clean"
fi
shake_modules="$(git ls-files 'Theorems/*.lean' 'Linger/*/Proofs/*.lean' | sed 's/[.]lean$//; s#/#.#g')"
./lake shake --keep-implied Linger Linger.App.WorldCode.Main $shake_modules \
  > "$logs/shake.log" 2> "$logs/shake-build.log" \
  && [ ! -s "$logs/shake.log" ] \
  || { cat "$logs/shake.log" "$logs/shake-build.log"; fail "lake shake suggests import changes"; }
program_c="$(
  git ls-files 'Linger.lean' '*/CoreSpec*.lean' '*/CoreCode*.lean' '*/WorldSpec*.lean' \
      '*/WorldCode*.lean' ':!*/WorldCode/Checks.lean' \
    | awk -F/ '$1 == "packages" { rel = substr($0, length($1 "/" $2 "/") + 1)
        sub(/[.]lean$/, ".c", rel); print $1 "/" $2 "/.lake/build/ir/" rel; next }
      { sub(/[.]lean$/, ".c"); print ".lake/build/ir/" $0 }')"
[ -n "$program_c" ] || fail "no generated C named for the program's modules"
lean_init=0
grep -l '^lean_initialize();$' $program_c || lean_init=$?
[ "$lean_init" -ne 0 ] \
  || fail "a program module uses the Lean package; every process would initialize the whole Lean frontend"
[ "$lean_init" -eq 1 ] || fail "could not read the generated C of every program module"

say "1b. generated Lean / C shim ABI"
abi_dir="$(mktemp -d "${TMPDIR:-/tmp}/linger-abi.XXXXXX")"
trap 'rm -r "$abi_dir"' EXIT HUP TERM
awk '/^lean_object\* linger_[[:alnum:]_]+\([^;]*\);$/ {
  sub(/\(\);$/, "(void);"); print; count++
} END { if (!count) exit 1 }' packages/os/.lake/build/ir/Os/WorldSpec.c > "$abi_dir/prototypes" \
  || fail "no generated shim prototypes"
sed 's/^lean_object\* //; s/(.*//' "$abi_dir/prototypes" | sort > "$abi_dir/generated"
sed -n 's/^LEAN_EXPORT lean_obj_res \(linger_[[:alnum:]_]*\)(.*/\1/p' packages/os/c/shim.c \
  | sort > "$abi_dir/exports"
sed -n 's/^@\[extern "\(linger_[[:alnum:]_]*\)"\].*/\1/p' packages/os/Os/WorldSpec.lean \
  | sort > "$abi_dir/externs"
cmp -s "$abi_dir/generated" "$abi_dir/exports" \
  || fail "generated ABI and C export inventories differ"
cmp -s "$abi_dir/generated" "$abi_dir/externs" \
  || fail "generated ABI and Lean extern inventories differ"
{
  printf '%s\n' '#define _GNU_SOURCE' '#include <lean/lean.h>'
  cat "$abi_dir/prototypes"
  printf '%s\n' '#include "shim.c"'
} > "$abi_dir/check.c"
abi_cc="$(command -v clang)" || fail "clang missing for ABI check"
abi_prefix="$(./lake env lean --print-prefix)"
"$abi_cc" -fsyntax-only -Wall -Werror -Wstrict-prototypes \
  -isystem "$abi_prefix/include" -I "$PWD/packages/os/c" "$abi_dir/check.c" \
  || fail "C shim conflicts with the generated Lean ABI"
rm -r "$abi_dir"
trap - EXIT HUP TERM
for twin in Terminal_Vt_Row_mendFast Terminal_Vt_Ring_pushFast Terminal_Vt_Vt_scrollUpPushFast \
    Terminal_Vt_Vt_unpadAboveFast Terminal_Vt_Vt_putCellFast Terminal_Vt_Vt_mendRowFast \
    Terminal_Vt_Vt_lineFeedFast Terminal_Vt_Vt_printAdvanceFast Terminal_Vt_Vt_stepGroundFast \
    Terminal_Vt_Vt_settleFast Terminal_Render_rowAnsiLinear Terminal_Mediation_feedLinear; do
  awk -v twin="$twin" '
    /^(LEAN_EXPORT|static) .*[)][{]$/ { fn = $0 }
    $0 ~ ("= lp_[[:alnum:]]+_[[:alnum:]_]*" twin "[(]") && fn !~ (twin "___boxed[(]") { n++ }
    END { exit !n }' $program_c \
    || fail "compiled code no longer calls $twin: its @[csimp] replacement is gone"
done
grep -qF '(void*)lp_linger_Linger_Session_stepInPlace,' .lake/build/ir/Linger/Session/CoreCode/Machine.c \
  || fail "the session's bundle no longer holds stepInPlace: its @[csimp] replacement is gone"

say "2. hygiene, source gates, formatting and semantic lint"
./lake lint || fail "lint"

say "2b. pure code's csimp replacements + runtime emitter classification"
./lake env lean Verify/Coverage.lean > "$logs/coverage.log" 2>&1 \
  || { cat "$logs/coverage.log"; fail "csimp check and emitter classification"; }
grep '^pure code:' "$logs/coverage.log" || true
tail -1 "$logs/coverage.log" | grep -q '^FAILURES: 0$' || fail "coverage gate"
printf '  coverage and emitter checks: OK (details: %s/coverage.log)\n' "$logs"

say "2c. verifier regression tests (CI policy, caches and suite isolation)"
./.lake/build/bin/suites --suites ci:82 hygiene:81 \
  || fail "verifier regression checks (see $logs/linger-ci.out and linger-hygiene.out)"

say "2d. headline theorems (Challenge.lean against Theorems/Solution.lean)"
./lake script run software_challenge/lint > "$logs/challenge-lint.log" 2>&1 \
  || { grep -v '^[✔⣿]' "$logs/challenge-lint.log" | tail -20; fail "the challenge library's lint refused linger (see $logs/challenge-lint.log)"; }
./lake comparator --inadvisably-no-sandbox > "$logs/comparator.log" 2>&1 \
  || { grep -v '^Exporting' "$logs/comparator.log" | tail -20; fail "lake comparator rejected the headline theorems (see $logs/comparator.log)"; }
[ "$(tail -1 "$logs/comparator.log")" = 'Your solution is okay!' ] \
  || fail "lake comparator did not accept the headline theorems (see $logs/comparator.log)"
if grep '^warning' "$logs/comparator.log"; then
  fail "Challenge.lean has warnings (see $logs/comparator.log)"
fi

say "2e. packages (each package's build, statement, imports, lint and headline theorems, on its own)"
for pkg in packages/*/; do
  pkg="${pkg%/}"
  name="$(basename "$pkg")"
  (cd "$pkg" && ../../lake --rehash --wfail build) > "$logs/$name-build.log" 2>&1 \
    || { tail -30 "$logs/$name-build.log"; fail "$pkg does not build (see $logs/$name-build.log)"; }
  if grep -qE '^(warning|error)' "$logs/$name-build.log"; then
    grep -E '^(warning|error)' "$logs/$name-build.log"
    fail "$pkg is not warning-clean"
  fi
  pkg_modules="$(cd "$pkg" && {
    awk '/^[[:space:]]*roots :=/ { on = 1 } on { print; if (/\]/) exit }' lakefile.lean \
      | grep -o '`[[:alnum:]_.]*' | tr -d '`' | grep -Ev '[.]Tests([.]|$)|[.]WorldCode[.]Checks$'
    git ls-files -- '*/Proofs.lean' '*/Proofs/*.lean' '*/Theorems/*.lean' | sed 's/[.]lean$//; s#/#.#g'
  })"
  printf '%s\n' "$pkg_modules" | grep -qx '[[:alnum:]]*[.]Solution' \
    || fail "$pkg's library names no solution among the roots shake reads"
  (cd "$pkg" && ../../lake shake --keep-implied $pkg_modules) \
    > "$logs/$name-shake.log" 2> "$logs/$name-shake-build.log" \
    && [ ! -s "$logs/$name-shake.log" ] \
    || { cat "$logs/$name-shake.log" "$logs/$name-shake-build.log"; fail "lake shake suggests import changes in $pkg"; }
  (cd "$pkg" && ../../lake script run software_challenge/lint) > "$logs/$name-lint.log" 2>&1 \
    || { grep -v '^[✔⣿]' "$logs/$name-lint.log" | tail -20; fail "the challenge library's lint refused $pkg (see $logs/$name-lint.log)"; }
  (cd "$pkg" && ../../lake comparator --inadvisably-no-sandbox) > "$logs/$name-comparator.log" 2>&1 \
    || { grep -v '^Exporting' "$logs/$name-comparator.log" | tail -20; fail "lake comparator rejected $pkg's headline theorems"; }
  [ "$(tail -1 "$logs/$name-comparator.log")" = 'Your solution is okay!' ] \
    || fail "lake comparator did not accept $pkg's headline theorems (see $logs/$name-comparator.log)"
  printf '  %s: build, statement, imports, lint and headline theorems OK\n' "$pkg"
done

say "2f. world claims (every check, linger's and each package's)"
run_checks() {
  rc_name="$1"; rc_dir="$2"; rc_want="$3"; shift 3
  (cd "$rc_dir" && "$@") > "$logs/checks-$rc_name.log" 2>&1 \
    || { tail -20 "$logs/checks-$rc_name.log"; fail "a check of $rc_name failed (see $logs/checks-$rc_name.log)"; }
  [ "$(tail -1 "$logs/checks-$rc_name.log")" = "Tests: $rc_want of $rc_want passed" ] \
    || fail "$rc_name ran other checks than the $rc_want its modules mark (see $logs/checks-$rc_name.log)"
  printf '  %s: %s checks OK\n' "$rc_name" "$rc_want"
}
marked() { cat "$@" | grep -c '^@[[]tests '; }
run_checks linger . "$(marked Linger/*/WorldCode/Checks.lean)" ./.lake/build/bin/checks
if [ -x /usr/bin/systemd-tmpfiles ] || [ -x /bin/systemd-tmpfiles ]; then cleaner_skips=0
else cleaner_skips=1; fi
cleaner_skipped="$(grep -c '^SKIP Cleaner[.]Ages: ' "$logs/checks-linger.log" || true)"
[ "$cleaner_skipped" -eq "$cleaner_skips" ] \
  || { grep '^SKIP Cleaner[.]Ages: ' "$logs/checks-linger.log" || true
       fail "the check of Cleaner.Ages skipped $cleaner_skipped times, not $cleaner_skips (see $logs/checks-linger.log)"; }
for dir in packages/*/; do
  dir="${dir%/}"
  [ -n "$(git ls-files -- "$dir/*/WorldCode/Checks.lean")" ] || continue
  run_checks "$(basename "$dir")" "$dir" "$(marked "$dir"/*/WorldCode/Checks.lean)" ../../lake test
done

say "3. posix shim smoke tests"
shim_out="$logs/shim.out"
./.lake/build/bin/lingertest > "$shim_out" 2>&1 \
  || { tail -25 "$shim_out"; fail "lingertest"; }
tail -1 "$shim_out" | grep -q '^ALL PASS$' || fail "lingertest"
shim_n="$(grep -c '^PASS ' "$shim_out")"
if [ -d /proc/self ]; then shim_want=161; else shim_want=154; fi
[ "$shim_n" -eq "$shim_want" ] \
  || fail "lingertest ran $shim_n checks (expected exactly $shim_want)"

socket_root=/tmp
sentinel_dir="$(mktemp -d "$socket_root/linger-verify-sentinel.XXXXXX")"
sentinel_name="sentinel-$$"
cleanup_sentinel() {
  LINGER_DIR="$sentinel_dir" ./.lake/build/bin/linger kill "$sentinel_name" >/dev/null 2>&1 || true
  [ ! -e "$sentinel_dir" ] || rm -r "$sentinel_dir"
}
trap cleanup_sentinel EXIT HUP TERM
LINGER_DIR="$sentinel_dir" ./.lake/build/bin/linger start "$sentinel_name" sleep 600
LINGER_DIR="$sentinel_dir" ./.lake/build/bin/linger ls --porcelain "$sentinel_name" \
  | grep -q '"state":"live"' || fail "sentinel session did not start"
default_dirs() {
  { env -u LINGER_DIR ./.lake/build/bin/linger --version
    env -u LINGER_DIR -u XDG_RUNTIME_DIR -u XDG_STATE_HOME -u HOME ./.lake/build/bin/linger --version
  } | sed -n 's/^sockets: //p; s/^state: *//p' | sort -u
}
default_listing() {
  default_dirs | while IFS= read -r dir; do
    if [ -d "$dir" ]; then
      printf '%s:\n' "$dir"
      ls -A "$dir" 2>&1 || true
    else
      printf '%s: absent\n' "$dir"
    fi
  done
}
[ "$(default_dirs | awk 'END { print NR }')" -ge 2 ] \
  || fail "linger --version does not name its default directories"
defaults_before="$(default_listing)"

say "4. live suites (separate processes, at most four at once)"
if [ -d /proc/self ]; then
  agent_skips=0 resume_skips=0 robust_skips=0 title_skips=0 quiet_skips=0 upgrade_skips=0
  interop_skips=0 overview_skips=0 remote_skips=0 crash_skips=0 delivery_skips=0
else
  agent_skips=3 resume_skips=7 robust_skips=9 title_skips=3 quiet_skips=4 upgrade_skips=1
  interop_skips=1 overview_skips=4 remote_skips=1 crash_skips=5 delivery_skips=2
fi
thp_skips=0
if [ ! -d /proc/self ] || [ ! -d /sys/kernel/mm/transparent_hugepage ]; then
  thp_skips=1
fi
prlimit_skips=0
[ -x /usr/bin/prlimit ] || prlimit_skips=1
attach_skips=$((2 * thp_skips + 2 * prlimit_skips))
[ -d /proc/self ] || attach_skips=$((attach_skips + 1))
resume_skips=$((resume_skips + prlimit_skips))
robust_skips=$((robust_skips + 2 * prlimit_skips))
serve_skips=$prlimit_skips
crash_skips=$((crash_skips + 3 * prlimit_skips))
agent_skips=$((agent_skips + thp_skips))
remote_skips=$((remote_skips + thp_skips))
if [ "$(uname -s)" = Darwin ]; then
  robust_skips=$((robust_skips + 6))
fi
./.lake/build/bin/suites --suites \
  manager:174 delivery:95:$delivery_skips attach:166:$attach_skips agent:93:$agent_skips \
  resume:110:$resume_skips watch:60 title:21:$title_skips graphics:9 robust:89:$robust_skips \
  interop:75:$interop_skips recipes:35 status:60 terminal:41 overview:63:$overview_skips \
  remote:111:$remote_skips shells:3 identity:82 \
  quiet:7:$quiet_skips upgrade:57:$upgrade_skips crash:55:$crash_skips keyboard:31 rename:22 \
  api:13 serve:99:$serve_skips table:56 \
  || fail "live suites (see $logs/linger-*.out)"
defaults_after="$(default_listing)"
if [ "$defaults_after" != "$defaults_before" ]; then
  printf '%s\n' "$defaults_before" > "$logs/defaults-before"
  printf '%s\n' "$defaults_after" > "$logs/defaults-after"
  diff "$logs/defaults-before" "$logs/defaults-after" >&2 || true
  fail "the live suites changed a directory a plain linger uses (diff above); a suite may change only what it creates"
fi

LINGER_DIR="$sentinel_dir" ./.lake/build/bin/linger ls --porcelain "$sentinel_name" \
  | grep -q '"state":"live"' || fail "a suite terminated the unrelated sentinel session"
cleanup_sentinel
trap - EXIT HUP TERM
finish_phase
rm -r "$logs"
printf '\nVERIFY OK\n'
