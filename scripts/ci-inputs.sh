#!/bin/sh
# Identity of a completed verification, not a build-artifact cache key.
# Every tracked file is an input. Paths and modes matter as well as content.
set -eu
export LC_ALL=C

# The index supplies object IDs only after proving it matches the working inputs.
# Never issue a key for an untracked source, an unstaged edit or an empty census.
# The comparison writes nothing: `git diff` refreshes the index under its lock, which a read killed
# meanwhile leaves behind, and `git status` with optional locks off does not (Verify.Ci).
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

# Image identity is part of the digest itself, so a hosted image update cannot
# borrow a success from its predecessor. Verify.Ci changes each field independently.
printf '%s\n' "${RUNNER_OS-}" "${RUNNER_ARCH-}" "${ImageOS-}" "${ImageVersion-}" \
  "$inputs" | git hash-object --stdin
