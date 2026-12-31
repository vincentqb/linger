#!/bin/sh
set -e
cd "$(dirname "$0")/.."

sh scripts/hygiene.sh
sh scripts/gates.sh
pre-commit validate-config

if command -v actionlint > /dev/null; then
  actionlint -shellcheck="" -pyflakes=""
else
  printf 'actionlint absent; the workflow file is not checked\n'
fi

if command -v lean-fmt > /dev/null; then
  unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE
  logs="$(mktemp -d "${TMPDIR:-/tmp}/linger-lint.XXXXXX")"
  trap 'rm -r "$logs"' EXIT
  lean-fmt format --check > "$logs/fmt.log" 2>&1 \
    || { cat "$logs/fmt.log" >&2; exit 1; }
  printf 'layout: %s\n' "$(head -1 "$logs/fmt.log")"
  lean-fmt check > "$logs/lint.log" 2>&1 \
    || { cat "$logs/lint.log" >&2; exit 1; }
  for pkg in $(git ls-files 'packages/*/lakefile.lean' | sed 's#/lakefile[.]lean$##'); do
    (cd "$pkg" && lean-fmt format --check && lean-fmt check) > "$logs/package.log" 2>&1 \
      || { cat "$logs/package.log" >&2; exit 1; }
    printf 'layout and lint of %s: OK\n' "$pkg"
  done
  printf 'semantic lint: OK\n'
elif [ "${GITHUB_ACTIONS-}" = true ] && [ "${RUNNER_OS-}" = Linux ]; then
  printf 'the pinned formatter is missing from Linux CI\n' >&2
  exit 1
else
  printf 'lean-fmt absent; layout and semantic lint unchecked\n'
fi
