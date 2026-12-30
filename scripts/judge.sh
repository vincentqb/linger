#!/bin/sh
set -e
root="$(cd "$(dirname "$0")/.." && pwd)"
dir="$1"
logs="$2"
name="$(basename "$dir")"
[ "$dir" != . ] || name=linger
fail() {
  printf 'VERIFY FAIL: %s\n' "$1" >&2
  exit 1
}
cd "$root/$dir"
if [ "$dir" != . ]; then
  "$root/lake" --rehash --wfail build > "$logs/$name-build.log" 2>&1 \
    || { tail -30 "$logs/$name-build.log"; fail "$dir does not build (see $logs/$name-build.log)"; }
  if grep -E '^(warning|error)' "$logs/$name-build.log"; then
    fail "$dir is not warning-clean"
  fi
  modules="$({
    awk '/^[[:space:]]*roots :=/ { on = 1 } on { print; if (/\]/) exit }' lakefile.lean \
      | grep -o '`[[:alnum:]_.]*' | tr -d '`' | grep -Ev '[.]Tests([.]|$)|[.]WorldCode[.]Checks$'
    git ls-files -- '*/Proofs.lean' '*/Proofs/*.lean' '*/Theorems/*.lean' | sed 's/[.]lean$//; s#/#.#g'
  })"
  printf '%s\n' "$modules" | grep -qx '[[:alnum:]]*[.]Solution' \
    || fail "$dir's library names no solution among the roots shake reads"
  "$root/lake" shake --keep-implied $modules \
    > "$logs/$name-shake.log" 2> "$logs/$name-shake-build.log" \
    && [ ! -s "$logs/$name-shake.log" ] \
    || { cat "$logs/$name-shake.log" "$logs/$name-shake-build.log"; fail "lake shake suggests import changes in $dir"; }
fi
"$root/lake" script run software_challenge/lint > "$logs/$name-lint.log" 2>&1 \
  || { grep -v '^[✔⣿]' "$logs/$name-lint.log" | tail -20; fail "the challenge library's lint refused $name (see $logs/$name-lint.log)"; }
"$root/lake" comparator --inadvisably-no-sandbox > "$logs/$name-comparator.log" 2>&1 \
  || { grep -v '^Exporting' "$logs/$name-comparator.log" | tail -20; fail "lake comparator rejected the headline theorems of $name (see $logs/$name-comparator.log)"; }
[ "$(tail -1 "$logs/$name-comparator.log")" = 'Your solution is okay!' ] \
  || fail "lake comparator did not accept the headline theorems of $name (see $logs/$name-comparator.log)"
if grep '^warning' "$logs/$name-comparator.log"; then
  fail "the challenge of $name has warnings (see $logs/$name-comparator.log)"
fi
printf '  %s: OK\n' "$name"
