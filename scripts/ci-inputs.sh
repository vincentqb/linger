#!/bin/sh
set -eu
export LC_ALL=C

changes="$(GIT_OPTIONAL_LOCKS=0 git status --porcelain --untracked-files=no -- .)" || {
  echo 'verification inputs: git status cannot read the inputs' >&2
  exit 1
}
if printf '%s\n' "$changes" | grep -q '^.[^ ]'; then
  echo 'verification inputs: unstaged changes' >&2
  exit 1
fi
untracked="$(git ls-files --others --exclude-standard -- .)"
[ -z "$untracked" ] || {
  echo 'verification inputs: untracked files' >&2
  exit 1
}
inputs="$(git ls-files --stage -- .)"
[ -n "$inputs" ] || {
  echo 'verification inputs: empty inventory' >&2
  exit 1
}

printf '%s\n' "${RUNNER_OS-}" "${RUNNER_ARCH-}" "${ImageOS-}" "${ImageVersion-}" \
  "$inputs" | git hash-object --stdin
